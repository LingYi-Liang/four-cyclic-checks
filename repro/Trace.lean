import OrderFour
import Lean.Util.FoldConsts

/- Read-only diagnostic. The proof never imports this file. Include internal
   declarations when following type and value references, stopping at Mathlib. -/
open Lean
set_option autoImplicit false
private def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let modName := env.header.moduleNames[idx.toNat]!
  guard ((`OrderFour).isPrefixOf modName)
  return modName

#eval show CoreM Unit from do
  let env ← getEnv
  let mut todo := [`OrderFour.Paper.full, `OrderFour.Paper.fixed_spectrum,
    `OrderFour.Paper.periodic, `OrderFour.Statement.theorem_one,
    `OrderFour.Statement.periodic_grid, `OrderFour.Statement.realised]
  let mut seen : NameSet := {}
  let mut lines := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some m := moduleOf env n | throwError "Target outside OrderFour: {n}"
    let some info := env.find? n | throwError "Missing declaration: {n}"
    let mut refs := #[]
    for k in info.getUsedConstantsAsSet do
      if k != n && (moduleOf env k).isSome then
        refs := refs.push k.toString
        todo := k :: todo
    lines := lines.push (String.intercalate "\t" ([m.toString,n.toString] ++ refs.toList))
  IO.println (String.intercalate "\n" lines.toList)
