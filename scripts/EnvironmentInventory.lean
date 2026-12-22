import SparseMatrixBloom

/-! Lists the definitions, theorems and structures of the library which are present in the compiled
environment; constructors, projections, recursors and automatically generated lemmas are left
out. -/

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array Name := #[]
  for (n, c) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`SparseMatrixBloom).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if n.isInternalDetail || isPrivateName n || isAuxRecursor env n || isNoConfusion env n
        || env.isProjectionFn n || isReservedName env n then continue
    if ← isMatcher n then continue
    if (← findDeclarationRanges? n).isNone then continue
    match c with
    | .thmInfo _ | .defnInfo _ | .inductInfo _ | .axiomInfo _ | .opaqueInfo _ => out := out.push n
    | _ => continue
  for n in out.qsort Name.lt do IO.println s!"env {n}"
