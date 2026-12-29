import Lake.Check.Compare
import Lake.Check.Axioms

/- Only read exported data. No challenge, solution, Lake project or proof
   code is imported. The two checks are from Lean 4.37.1's Lake.Check.
   Kernel replay is a separate required step. -/
set_option autoImplicit false
open Lake.Check

def main (args : List String) : IO Unit := do
  let challengeFile :: proofFile :: spec :: names := args
    | throw (IO.userError "Expected challenge, proof, primitive list and target names")
  if names.isEmpty then throw (IO.userError "No targets")
  let primitives := (spec.splitOn ",").toArray.map String.toName
  let legal := #["propext", "Classical.choice", "Quot.sound"].map String.toName
  let targets := names.toArray.map String.toName
  let read (file : String) := do
    let f ← IO.FS.Handle.mk file .read
    LeanExport.parseStream (.ofHandle f)
  let challenge ← read challengeFile
  let solution ← read proofFile
  IO.ofExcept (compareAt challenge solution (targets ++ legal) #[] primitives)
  IO.println s!"MATCH {targets.size}"
  IO.ofExcept (checkAxioms solution targets #[] legal)
  IO.println "AXIOMS OK"
