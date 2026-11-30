module

import Lean.Elab.Command
import Lean.Util.FoldConsts
meta import Lean.Elab.Command

open Lean

/-! Traverse the actual declaration bodies, including private imports. Build the target from
its pinned source before running this audit. -/

private def audit (target : Name) (modulePrefixes : Array Name) : IO Unit := do
  let env ← importModules #[{ module := target }] {} (trustLevel := 0)
  let owned (name : Name) := modulePrefixes.any (·.isPrefixOf name)
  let imports := env.allImportedModuleNames
  let decls := env.constants.toList.filterMap fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => if owned imports[idx.toNat]! then some name else none
    | none => none
  for modulePrefix in modulePrefixes do
    unless imports.any (modulePrefix.isPrefixOf ·) do
      throw <| IO.userError s!"No imported modules found for {modulePrefix}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut pending := decls.toArray
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name
      | throw <| IO.userError s!"Declaration body audit could not resolve {name}"
    if let .axiomInfo _ := info then
      axioms := axioms.insert name
    for dep in info.getUsedConstantsAsSet.toList do
      pending := pending.push dep
    if let .recInfo recursor := info then
      for rule in recursor.rules do
        pending := pending ++ rule.rhs.getUsedConstants
  let bad := axioms.toArray.filter fun name => !allowed.contains name
  unless bad.isEmpty do
    throw <| IO.userError s!"Unexpected axioms: {bad.toList}"
  let privateCount := decls.countP fun name => isPrivateName name
  let moduleCount := imports.countP owned
  IO.println s!"Audited {decls.length} declarations ({privateCount} private) in {moduleCount} modules via private olean bodies."
  IO.println s!"Axioms: {axioms.toArray.toList}"

#eval audit `Silmaril.Automata.CA.Life.Universality.Thms
  #[`LeanTheory, `Silmaril.Automata.CA, `Silmaril.Proofs.Automata.CA]
