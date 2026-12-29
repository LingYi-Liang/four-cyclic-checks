"""Independent arithmetic fixtures. Never imported into a paper proof."""
from export import ALLOWED, PRIMITIVE, QUOT, compile_module, export_module, save
from replay import run_engine
from tools import BUILD, CHECK, EXE, environment, require, toolchain

TARGET = ["Control.test"]
HEADER = "def Control.bound : Nat := 3\n"
CLAIM = "theorem Control.test : Control.bound % 2 = 1 := "
CASES = {
    "reference": HEADER + CLAIM + "by sorry",
    "valid": HEADER + CLAIM + "rfl",
    "premise": HEADER + "theorem Control.test : True → Control.bound % 2 = 1 := fun _ => rfl",
    "definition": "def Control.bound : Nat := 5\n" + CLAIM + "rfl",
    "axiom": HEADER + "axiom Control.loan : Control.bound % 2 = 1\n" + CLAIM + "Control.loan",
    "hole": HEADER + CLAIM + "by sorry",
}
ERRORS = {
    "premise": "theorem statement do not match",
    "definition": "does not match between",
    "axiom": "Illegal axiom detected: 'Control.loan'",
    "hole": "Illegal axiom detected: 'sorryAx'",
}


def controls(work):
    folder = work / "controls"
    folder.mkdir()
    build, check = toolchain(BUILD), toolchain(CHECK)
    env = environment(build, [folder])
    for case, text in CASES.items():
        name = "Fixture" + case.title()
        (folder / (name + ".lean")).write_text(text + "\n", encoding="utf8")
        compile_module(folder, env, build / ("lean" + EXE), name, case in ("reference", "hole"))
        export_module(folder, env, name, QUOT + TARGET + ALLOWED + PRIMITIVE, folder / (case + ".ndjson"))
    outcomes = {}
    for case in ["valid", *ERRORS]:
        row, text = run_engine("compare", check, folder / case, folder / "reference.ndjson",
                               folder / (case + ".ndjson"), TARGET, purpose="control: " + case)
        ok = (row["status"] == "PASS" if case == "valid" else
              row["code"] == 1 and ERRORS[case] in text)
        require(ok, "Unexpected result for control: " + case)
        print("  Accepted" if case == "valid" else "  Rejected as expected", flush=True)
        outcomes[case] = dict(row, expected=True, message=text)
    save(folder / "results.json", outcomes)
    print("Arithmetic control accepted. All four altered proofs rejected as expected.", flush=True)
    return outcomes
