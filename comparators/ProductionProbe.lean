import BaileyKeating
import Solution
import CorrectedOrthogonal.Solution

/-! Inspect declarations owned by the project and the solution modules.
Imported Mathlib axioms are covered separately by Comparator's transitive
allowlist for each checked solution. -/

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for (decl, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.allImportedModuleNames[idx]!
    if mod.getRoot == `BaileyKeating || mod.getRoot == `CorrectedOrthogonal ||
        mod == `Solution || mod == `ComparatorObjects then
      if info.isAxiom then
        logError m!"Unexpected project axiom: {decl}"
      if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
        logError m!"Proof placeholder in {decl}"
  logInfo "Production and solution declaration scan complete."
