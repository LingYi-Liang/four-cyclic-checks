"""Run from a checkout with the pinned Lean toolchain and Mathlib available."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def fail(reason):
    raise SystemExit(reason)


def run(*args, capture=False, source=None):
    result = subprocess.run(
        args, cwd=ROOT, input=source, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
    )
    if result.returncode:
        if capture:
            print(result.stdout, file=sys.stderr)
        fail(f"Command failed ({result.returncode}) {' '.join(args)}")
    return result.stdout


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def inventory():
    """Check this repository's declaration conventions and import coverage."""
    modules = sorted((ROOT / "OrderFour").glob("*.lean"))
    target = [f"import OrderFour.{p.stem}" for p in modules]
    if read("OrderFour.lean").splitlines() != target:
        fail("Root imports differ from source modules.")
    wanted = []
    for file in modules:
        src = re.sub(r"/-.*?-/|--[^\n]*", " ", read(file), flags=re.S)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", src):
            fail(f"Unexpected proof escape or external implementation in {file.name}")
        for match in re.finditer(
            r"(?m)^(?:@\[[^\]]*\]\s+)?(?:lemma|theorem)\s+([\w.']+)", src
        ):
            space = re.findall(r"(?m)^namespace ([\w.]+)", src[:match.start()])[-1]
            wanted.append(space + "." + match[1])
    listed = re.findall(r"(?m)^#print axioms ([\w.']+)$", read("Audit.lean"))
    if not wanted or wanted != listed or len(set(wanted)) != len(wanted):
        fail("The public theorem list differs from Audit.lean.")
    return modules, set(wanted)


def audit(output, names):
    seen, deps = set(), set()
    for line in output.splitlines():
        if not line.strip():
            continue
        rec = re.fullmatch(
            r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line
        )
        if not rec or rec[1] in seen:
            fail(f"Unexpected audit line {line!r}")
        seen.add(rec[1])
        if rec[2]:
            deps.update(s.strip() for s in rec[2].split(","))
    if seen != names:
        fail(f"Theorem inventory mismatch {sorted(seen ^ names)!r}")
    if deps - ALLOWED:
        fail(f"Unexpected axioms {sorted(deps - ALLOWED)!r}")
    return deps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="Replay imports and the library in an empty Lean environment.")
    parser.add_argument("--full", metavar="DECLARATION", help="Also require a named audited theorem of the unrestricted finite type.")
    args = parser.parse_args()
    modules, names = inventory()
    run("lake", "--wfail", "build")
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    deps = audit(run(*lean, "Audit.lean", capture=True), names)
    run(*lean, "Statements.lean")
    print(f"Checked {len(names)} public theorems in {len(modules)} modules.")
    print(f"Transitive axioms used {sorted(deps)}")
    if args.replay:
        run("lake", "env", "leanchecker", "--fresh", "-v", "OrderFour")
        print("Fresh kernel replay passed.")
    if args.full:
        if args.full not in names:
            fail("The requested full theorem is not in the audited inventory.")
        # Direct type assignment. No local construction assumptions or tactics.
        probe = read("Statements.lean") + "\nexample : OrderFour.Contract.Full := @" + args.full + "\n"
        run(*lean, "--stdin", source=probe)
        print(f"Full finite type checked for {args.full}.")
    else:
        print("All sizes: partition process, size formula and divisibility.")
        print("All conclusions: m < 2q or N <= mp. General derivation assumes Paper.Remaining.")
        print("No proof of the unrestricted finite claim has been certified by this run.")


if __name__ == "__main__":
    main()
