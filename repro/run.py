"""Reproduce the five checks independently of the original project workspace."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import subprocess
import sys
import tempfile

from controls import controls
from export import compile_side, matching_replay, save, sha, verify_targets
from replay import unpack, verify_data
from tools import ROOT, require, setup


def run(args):
    verify_targets()
    if args.mode == "setup":
        setup()
        return
    if args.work:
        work = args.work.resolve()
        work.mkdir(exist_ok=True, parents=True)
        require(not any(work.iterdir()), "Choose an empty work directory")
    else:
        parent = ROOT / ".lake" / "reproduction"
        parent.mkdir(exist_ok=True, parents=True)
        work = Path(tempfile.mkdtemp(prefix=args.mode + "-", dir=parent))
    print("Results:", work, flush=True)
    if args.mode == "controls":
        controls(work)
        return
    if args.mode == "replay":
        if args.rebuild_challenge:
            compile_side(work, False)
            unpack(args.assets, work, ("solution",))
        else:
            unpack(args.assets, work)
        verify_data(work)
        print("DATA_CHECKS_PASSED. This run did not replay compiled modules with Lean4Lean.")
        return

    outputs = {s: compile_side(work, s == "solution") for s in ("challenge", "solution")}
    if args.mode == "export":
        print("EXPORTED. No cross-check has been run.")
        return
    probes = controls(work)
    checks = verify_data(work, with_probe=True)
    compat = matching_replay(work)
    for side, value in outputs.items():
        require(sha(work / (side + ".ndjson")) == value["sha256"], "Input changed: " + side)
    status = "PASS_WITH_COMPAT" if checks["reader_probe"]["same_error"] else "PASS"
    save(work / "report.json", dict(status=status, finished=datetime.now(timezone.utc).isoformat(),
         exports=outputs, data=checks, controls=probes, matching_lean4lean=compat))
    print(status, work / "report.json")
    if status == "PASS_WITH_COMPAT":
        print("4.37.1 reader failed on both the arithmetic control and the paper.")
        print("The separate 4.33-series Lean4Lean replay of the compiled endpoints passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("setup", help="Fetch and build the pinned exporter and matching Lean4Lean driver")
    for name, description in (
        ("check", "Build both sides, check the controls and exports, replay compiled goals"),
        ("controls", "Exercise statement, definition, axiom and placeholder controls"),
        ("export", "Build the challenge and solution exports, without replay"),
        ("replay", "Check the published gzip assets using the 4.37.1 tools"),
    ):
        p = commands.add_parser(name, help=description)
        p.add_argument("--work", type=Path, help="Empty output directory (default: fresh directory under .lake)")
        if name == "replay":
            p.add_argument("--assets", type=Path, required=True, help="Directory of the downloaded .ndjson.gz files")
            p.add_argument("--rebuild-challenge", action="store_true",
                           help="Rebuild the statement export locally with 4.33.1 and Mathlib")
    try:
        run(parser.parse_args())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        print("Verification failed:", exc, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
