import Lean4Lean.Replay

/- Optional native entry point for 4.33-series Lean4Lean. Replay the
   conjunction of all named endpoints and their reachable constants. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "Expected the local Envelope module")
  initSearchPath (← findSysroot)
  let n ← Lean4Lean.Replay.replayFromFresh `Envelope false false (some `AuditEnvelope.joint)
  if n == 0 then throw (IO.userError "No declarations replayed")
  IO.println s!"Lean4Lean checked {n} declarations from AuditEnvelope.joint"
