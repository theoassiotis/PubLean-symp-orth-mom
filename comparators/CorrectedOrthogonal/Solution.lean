import CorrectedOrthogonal.ComparatorObjects
import BaileyKeating.OrthogonalMainTheorem

noncomputable section

namespace BaileyKeating.ComparatorChecks

open Polynomial Filter Asymptotics MeasureTheory
open scoped BigOperators

theorem orthogonalCorrectedMain {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) (hq : 2 ≤ k * β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, 0 < N → p.eval (N : ℝ) = Analytic.momentSO N k β) ∧
      (∀ N : ℕ, 0 < N → p.eval (N : ℝ) = (Nat.card (Orthogonal.GT N k β) : ℝ)) ∧
      p.natDegree = (k * β) * (2 * (k * β) - 1) - k ∧
      p.leadingCoeff = soVolume hk hβ hq ∧ 0 < soVolume hk hβ hq ∧
      (fun N : ℕ => Analytic.momentSO N k β -
        soVolume hk hβ hq * (N : ℝ) ^ ((k * β) * (2 * (k * β) - 1) - k)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k * β) * (2 * (k * β) - 1) - k - 1)) := by
  exact orthogonal_corrected_main_theorem hk hβ hq

end BaileyKeating.ComparatorChecks
