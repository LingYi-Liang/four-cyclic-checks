"""Locate tools for the two phases. Only the explicit setup command downloads code."""
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EXE = ".exe" if os.name == "nt" else ""
CACHE = Path(os.environ.get("ORDERFOUR_TOOLS", ROOT / ".lake" / "repro-tools")).resolve()
BUILD = "4.33.1"
CHECK = "4.37.1"
EXPORT_REV = "15f6055e299ad5b89345e533cc2192f4cc00f659"
L4L_REV = "61ff34ddcc852e9cec61a73f3e688b6b2011b78e"
BATTERIES = "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d"
EXPORTER = CACHE / "export433" / ".lake/build/bin" / ("lean4export" + EXE)
REPLAY = CACHE / "rootcheck" / ".lake/build/bin" / ("rootcheck" + EXE)


def require(condition, why):
    if not condition:
        raise ValueError(why)


def call_text(args, cwd):
    return subprocess.check_output(args, cwd=cwd, encoding="utf8").strip()


def environment(bins, imports=()):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "ELAN_"))}
    env.update(PATH=str(bins) + os.pathsep + env["PATH"], LEAN_NUM_THREADS="3",
               LEAN_PATH=os.pathsep.join(map(str, imports)))
    return env


def toolchain(version):
    key = "ORDERFOUR_LEAN433" if version == BUILD else "ORDERFOUR_LEAN437"
    if os.environ.get(key):
        folder = Path(os.environ[key]).resolve()
    elif shutil.which("elan"):
        prefix = call_text(["elan", "run", "leanprover/lean4:v" + version,
                            "lean", "--print-prefix"], ROOT)
        folder = Path(prefix).resolve() / "bin"
    else:
        exe = shutil.which("lean")
        require(exe, "Install Lean or set " + key + " to its bin directory")
        folder = Path(exe).resolve().parent
    banner = call_text([folder / ("lean" + EXE), "--version"], ROOT)
    require("version " + version + "," in banner, f"Expected Lean {version}. Check {key}. Got {banner}")
    return folder


def project_paths(solution):
    packages = ROOT / ".lake/packages"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))
    paths = []
    for dep in manifest["packages"]:
        path = packages / dep["name"]
        require(call_text(["git", "rev-parse", "HEAD"], path) == dep["rev"],
                "Dependency revision mismatch: " + dep["name"])
        compiled = path / ".lake/build/lib/lean"
        if compiled.is_dir():
            paths.append(compiled)
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Build Mathlib first")
    if solution:
        library = ROOT / ".lake/build/lib/lean"
        require((library / "OrderFour.olean").is_file(), "First run lake --wfail build")
        paths.append(library)
    return paths


def check_revision(path, revision):
    require(call_text(["git", "rev-parse", "HEAD"], path) == revision and
            not call_text(["git", "status", "--porcelain"], path), "Unexpected tool checkout: " + str(path))


def checkout(url, path, revision):
    if not path.exists():
        subprocess.run(["git", "clone", "--no-checkout", url, path], check=True)
        subprocess.run(["git", "checkout", "--detach", revision], cwd=path, check=True)
    check_revision(path, revision)


def setup():
    bins = toolchain(BUILD)
    toolchain(CHECK)
    CACHE.mkdir(parents=True, exist_ok=True)
    exporter = CACHE / "export433"
    l4l = CACHE / "lean4lean433"
    checkout("https://github.com/leanprover/lean4export.git", exporter, EXPORT_REV)
    checkout("https://github.com/digama0/lean4lean.git", l4l, L4L_REV)
    driver = CACHE / "rootcheck"
    driver.mkdir(exist_ok=True)
    shutil.copyfile(HERE / "ReplayRoot.lean", driver / "ReplayRoot.lean")
    shutil.copyfile(ROOT / "lean-toolchain", driver / "lean-toolchain")
    (driver / "lakefile.toml").write_text(
        'name = "rootcheck"\n[[require]]\nname = "lean4lean"\npath = "../lean4lean433"\n'
        '[[lean_exe]]\nname = "rootcheck"\nroot = "ReplayRoot"\nsupportInterpreter = true\n',
        encoding="utf8")
    for path, name in [(exporter, "lean4export"), (driver, "rootcheck")]:
        subprocess.run([bins / ("lake" + EXE), "--keep-toolchain", "build", name],
                       env=environment(bins), cwd=path, check=True)
    verify_driver()
    print("Ready:", CACHE)


def verify_driver():
    check_revision(CACHE / "lean4lean433", L4L_REV)
    driver = CACHE / "rootcheck"
    require((driver / "ReplayRoot.lean").read_text(encoding="utf8") ==
            (HERE / "ReplayRoot.lean").read_text(encoding="utf8"), "Rebuild the matching driver")
    require(call_text(["git", "rev-parse", "HEAD"], driver / ".lake/packages/batteries")
            == BATTERIES, "Unexpected batteries revision in rootcheck")
    require(REPLAY.is_file(), "Run setup first")
