"""Build two disjoint Lean environments. Challenge holes never enter the proof."""
import hashlib
import json
import re
import shutil
import subprocess
import time
from pathlib import Path

from tools import (BUILD, CACHE, EXE, EXPORTER, EXPORT_REV, HERE, REPLAY, check_revision,
                   environment, project_paths, require, toolchain, verify_driver)

CLAIMS = {
    "allConclusions": "FinitePaper",
    "shared": "CommonPaper",
    "attained": "RealisedPaper",
    "periodic": "PeriodicPaper",
    "limitedLine": "LineApplication",
}
NAMES = ["CheckPaper." + n for n in CLAIMS]
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
PRIMITIVE = ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
             "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
             "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam").split()
TARGETS = QUOT + NAMES + ALLOWED + PRIMITIVE
BASE = ["Fuglede.LineTarget", "Fuglede.Targets", "Independent"]


def sha(path):
    with Path(path).open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf8")


def verify_targets():
    config = json.loads((HERE / "comparator.json").read_text(encoding="utf8"))
    require(config == dict(challenge_module="Challenge", solution_module="Four",
                           theorem_names=NAMES, permitted_axioms=ALLOWED), "Unexpected target configuration")
    require((HERE / "targets.txt").read_text(encoding="utf8").splitlines() == TARGETS,
            "Unexpected export list")


def challenge():
    lines = ["import Independent", "set_option autoImplicit false"]
    for name, target in CLAIMS.items():
        lines.append(f"theorem CheckPaper.{name} : Independent.{target} := by sorry")
    return "\n".join(lines) + "\n"


def audit(text, names):
    seen, used = set(), set()
    for line in text.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        require(match and match[1] not in seen, "Malformed axiom report: " + line[:160])
        seen.add(match[1])
        if match[2]:
            used.update(match[2].split(", "))
    require(seen == set(names) and used <= set(ALLOWED), f"Unexpected theorem set or axiom: {seen}, {used}")
    return sorted(used)


def execute(argv, env, directory, label, output=None):
    log = directory / (label + ".txt")
    print(f"  {label}", flush=True)
    with log.open("wb") as dst:
        if output is None:
            proc = subprocess.run(argv, cwd=directory, env=env, stdout=dst, stderr=subprocess.STDOUT)
        else:
            with output.open("wb") as data:
                proc = subprocess.run(argv, cwd=directory, env=env, stdout=data, stderr=dst)
    txt = log.read_text(encoding="utf8", errors="replace")
    require(proc.returncode == 0, f"{label} exit {proc.returncode}: {txt[-1400:]}")
    if output is not None:
        require(not txt.strip(), "Exporter wrote diagnostics: " + txt[:500])
    return txt


def compile_module(directory, env, lean, name, stub=False):
    stem = name.replace(".", "/")
    flags = [] if stub else ["-DwarningAsError=true"]
    return execute([lean, "-j3", *flags, "-o", stem + ".olean", stem + ".lean"],
                   env, directory, name)


def export_module(directory, env, name, names, output):
    check_revision(CACHE / "export433", EXPORT_REV)
    require(EXPORTER.is_file(), "Run setup first")
    execute([EXPORTER, name, "--", *names], env, directory, "export-" + name, output)
    with output.open("rb") as stream:
        require(json.loads(stream.readline())["meta"]["lean"]["version"] == BUILD,
                "Unexpected export toolchain")
    return {"bytes": output.stat().st_size, "sha256": sha(output)}


def compile_side(work, solution):
    side, main = ("solution", "Four") if solution else ("challenge", "Challenge")
    home = work / side
    (home / "Fuglede").mkdir(parents=True)
    bins = toolchain(BUILD)
    lean = bins / ("lean" + EXE)
    env = environment(bins, [home, *project_paths(solution)])
    print("Building", side, flush=True)
    for name in BASE:
        rel = name.replace(".", "/") + ".lean"
        src = HERE / rel
        for imp in re.findall(r"(?m)^\s*import\s+(\S+)", src.read_text(encoding="utf8")):
            require(imp.startswith("Mathlib.") or imp in BASE[:2], "Unexpected import: " + imp)
        shutil.copyfile(src, home / rel)
        compile_module(home, env, lean, name)
    if solution:
        shutil.copyfile(HERE / "Four.lean", home / "Four.lean")
        compile_module(home, env, lean, main)
        shutil.copyfile(HERE / "Evidence.lean", home / "Evidence.lean")
        txt = execute([lean, "-DwarningAsError=true", "Evidence.lean"], env, home, "axioms")
        audit(txt, NAMES)
    else:
        (home / "Challenge.lean").write_text(challenge(), encoding="utf8")
        txt = compile_module(home, env, lean, main, stub=True)
        require(txt.count("declaration uses " + chr(96) + "sorry" + chr(96)) == len(NAMES),
                "Unexpected challenge diagnostics: " + txt[:360])
    result = export_module(home, env, main, TARGETS, work / (side + ".ndjson"))
    save(work / (side + ".json"), result)
    print(" ", side, result["sha256"], flush=True)
    return result


def matching_replay(work):
    """A different input path from the NDJSON replay of the five statements."""
    verify_driver()
    bins = toolchain(BUILD)
    src = work / "solution"
    require((src / "Four.olean").is_file(), "This check needs the compiled solution")
    where = work / "compatible"
    where.mkdir(exist_ok=True)
    env = environment(bins, [where, src, *project_paths(True)])
    shutil.copyfile(HERE / "Envelope.lean", where / "Envelope.lean")
    txt = compile_module(where, env, bins / ("lean" + EXE), "Envelope")
    used = audit(txt, ["AuditEnvelope.joint"])
    start = time.monotonic()
    log = execute([REPLAY], env, where, "lean4lean-433")
    match = re.search(r"Lean4Lean checked ([1-9][0-9]*) declarations from AuditEnvelope.joint", log)
    require(match, "Empty or incomplete Lean4Lean replay")
    result = dict(status="PASS", input="compiled-lean-4.33.1", declarations=int(match[1]),
                  seconds=round(time.monotonic() - start, 2), axioms=used, binary=sha(REPLAY))
    save(where / "result.json", result)
    print("Matching Lean4Lean:", result["declarations"], "declarations", flush=True)
    return result
