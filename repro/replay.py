"""Compare exported statements and check proof data. No project imports in this phase."""
import gzip
import json
import re
import subprocess
import tempfile
import time
from pathlib import Path

from tools import CHECK, EXE, HERE, environment, require, toolchain
from export import ALLOWED, NAMES, PRIMITIVE, save, sha

CHECKERS = ("compare", "con-leche", "con-ron", "nanoda", "paranoid", "lean")
PROBE_FAILURE = "uncaught exception: at Nat.mod: (kernel) unknown constant 'Decidable.intro'"


def unpack(assets, work, sides=("challenge", "solution")):
    """Only decompress the published pair. Require both transport and data hashes."""
    release = json.loads((HERE / "results" / "exports.json").read_text(encoding="utf8"))
    for side in sides:
        src = assets / (side + ".ndjson.gz")
        info = release[side]
        require(src.stat().st_size == info["gzip_bytes"] and sha(src) == info["gzip_sha256"],
                "Wrong release file: " + side)
        dest = work / (side + ".ndjson")
        with gzip.open(src, "rb") as stream, dest.open("xb") as out:
            while block := stream.read(1 << 20):
                require(out.tell() + len(block) <= info["bytes"], "Unexpected inflated size")
                out.write(block)
        require(dest.stat().st_size == info["bytes"] and sha(dest) == info["sha256"],
                "Wrong decompressed content: " + side)
        print(side, info["sha256"], flush=True)


def command(engine, bins, temp, challenge, proof, targets):
    def exe(name):
        return bins / (name + EXE)
    if engine == "compare":
        return [exe("lean"), "--run", HERE / "CompareExports.lean", challenge, proof,
                ",".join(PRIMITIVE), *targets]
    if engine in ("con-leche", "con-ron"):
        return [exe(engine), "--verified", "--jobs=2", "--compare", challenge, proof]
    if engine == "nanoda":
        conf = temp / "nanoda.json"
        save(conf, dict(export_file_path=str(proof), num_threads=2, permitted_axioms=ALLOWED,
                        unpermitted_axiom_hard_error=True, print_success_message=True,
                        pp_to_stdout=True, nat_extension=True, string_extension=True))
        return [exe("nanoda_bin"), conf]
    if engine == "lean4lean":
        return [exe("lean4lean"), "--import", proof]
    require(engine in ("paranoid", "lean"), "Unknown checker")
    name = "leanchecker-paranoid" if engine == "paranoid" else "leanchecker"
    return [exe(name), "--silent", "--from-export", proof]


def passed(engine, text, targets):
    if engine == "compare":
        return text.splitlines() == [f"MATCH {len(targets)}", "AXIOMS OK"]
    if engine in ("con-leche", "con-ron"):
        proved = re.findall(r"theorem (\S+) justified by the solution", text)
        return "(--verified)" in text and sorted(proved) == sorted(targets)
    if engine == "nanoda":
        return re.search(r"Checked [1-9]\d* declarations with no errors", text) is not None
    return True


def run_engine(engine, bins, folder, challenge, proof, targets, *, purpose=None):
    folder.mkdir(exist_ok=True, parents=True)
    log = folder / (engine + ".txt")
    print("Checking", engine, purpose or "", flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        cmd = command(engine, bins, Path(tmp), challenge.resolve(), proof.resolve(), targets)
        with log.open("wb") as stream:
            proc = subprocess.run(cmd, env=environment(bins), cwd=tmp, stdout=stream,
                                  stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf8", errors="replace").strip()
    if proc.returncode == 0:
        state = "PASS" if passed(engine, text, targets) else "INCONCLUSIVE"
    elif proc.returncode == 2 or "declined:" in text.lower():
        state = "NO_VERDICT"
    else:
        state = "FAILED"
    result = dict(status=state, code=proc.returncode, binary_sha256=sha(cmd[0]),
                  seconds=round(time.monotonic()-start, 2), log_sha256=sha(log))
    if purpose is None:
        print(" ", state, "exit", proc.returncode, flush=True)
        if state != "PASS":
            print(" ", text[:400], flush=True)
    return result, text


def verify_data(work, with_probe=False):
    bins = toolchain(CHECK)
    challenge, proof = work / "challenge.ndjson", work / "solution.ndjson"
    report = dict(inputs={f.name: sha(f) for f in (challenge, proof)},
                  targets=NAMES, checks={}, status="INCOMPLETE")
    out = work / "checks.json"
    for engine in CHECKERS:
        row, _ = run_engine(engine, bins, work / "logs", challenge, proof, NAMES)
        report["checks"][engine] = row
        save(out, report)
    require(all(v["status"] == "PASS" for v in report["checks"].values()),
            "A data check failed or gave no verdict. Inspect " + str(out))
    if with_probe:
        # The 4.37.1 Lean4Lean reader may also fail on a known-correct
        # 4.33.1 arithmetic theorem. Only that exact pair of errors qualifies.
        control = work / "controls"
        small, msg = run_engine("lean4lean", bins, control / "probe",
                                control / "reference.ndjson", control / "valid.ndjson", ["Control.test"],
                                purpose="reader on arithmetic control")
        main, txt = run_engine("lean4lean", bins, work / "logs", challenge, proof, NAMES,
                               purpose="reader on paper export")
        same = (small["code"] == main["code"] == 1 and txt == msg == PROBE_FAILURE and
                small["binary_sha256"] == main["binary_sha256"])
        report["reader_probe"] = dict(arithmetic=small, paper=main, same_error=same)
        save(out, report)
        if same:
            print("  INCOMPATIBLE on both inputs:", txt, flush=True)
        require(same or (small["status"] == main["status"] == "PASS"),
                "Unexpected Lean4Lean result. Inspect " + str(out))
    require(report["inputs"] == {f.name: sha(f) for f in (challenge, proof)}, "Inputs changed")
    report["status"] = "DATA_CHECKS_PASSED"
    save(out, report)
    return report
