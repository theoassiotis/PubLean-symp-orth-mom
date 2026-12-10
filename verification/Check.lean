import Solution
import CorrectedOrthogonal.Solution

noncomputable section
namespace BaileyKeating.ComparatorChecks
open Polynomial Filter Asymptotics MeasureTheory
open scoped BigOperators
example (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ,
      Analytic.momentSp N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.symplecticPolynomial k β

example (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ, 0 < N →
      Analytic.momentSO N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.orthogonalPolynomial k β

example (N k β : ℕ) :
    (Analytic.momentSp N k β : ℂ) = (Nat.card (GTSp N k β) : ℂ) := by
  exact BaileyKeating.ComparatorChecks.symplecticGTCount N k β

example (N k β : ℕ) :
    Analytic.momentSp N k β = (Nat.card (PrintedISp N k β) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.symplecticPrintedCount N k β

example (N k β : ℕ) :
    Analytic.momentSO N k β = (Nat.card (Orthogonal.GT N k β) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.orthogonalGTCount N k β

example (N k β : ℕ) :
    Analytic.momentSO N k β =
      ∑ ε : Fin (2 * (k * β)) → Bool, (Nat.card (reducedSector N k β ε) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.orthogonalReducedCount N k β

example (N : ℕ) :
    Analytic.momentSO N 1 1 = if N = 0 then 1 else 2 * ((N : ℝ) + 1) := by
  exact BaileyKeating.ComparatorChecks.orthogonalExceptional N

example {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N k β) ∧
      (∀ N : ℕ, p.eval (N : ℝ) = (Nat.card (PrintedISp N k β) : ℝ)) ∧
      p.natDegree = (k * β) * (2 * (k * β) + 1) - k ∧
      p.leadingCoeff = spVolume hk hβ ∧ 0 < spVolume hk hβ ∧
      (fun N : ℕ => Analytic.momentSp N k β -
        spVolume hk hβ * (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k - 1)) := by
  exact BaileyKeating.ComparatorChecks.symplecticMain hk hβ

example (N s : ℕ) :
    symmetryIntegral N s = (Nat.card (TypeC.Pattern (symmetryRectangle s N)) : ℂ) := by
  exact BaileyKeating.ComparatorChecks.symmetryCount N s

example (N s : ℕ) :
    (symmetryIntegral N s).re =
      (((∏ i : Fin s, ((N : ℚ) + (s - i.val : ℕ)) / (s - i.val : ℕ)) *
        ∏ i : Fin s, ∏ j ∈ Finset.Ioi i,
          (2 * (N : ℚ) + (s - i.val : ℕ) + (s - j.val : ℕ)) /
            ((s - i.val + (s - j.val) : ℕ) : ℚ) : ℚ) : ℝ) := by
  exact BaileyKeating.ComparatorChecks.symmetryProduct N s

example (s : ℕ) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = (symmetryIntegral N s).re) ∧
      p.natDegree = s * (s + 1) / 2 ∧ p.leadingCoeff = symmetryConstant s ∧
      volume (symmetryUnitRegion s) = ENNReal.ofReal (symmetryConstant s) ∧
      (fun N : ℕ => (symmetryIntegral N s).re -
        symmetryConstant s * (N : ℝ) ^ (s * (s + 1) / 2)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ (s * (s + 1) / 2 - 1)) := by
  exact BaileyKeating.ComparatorChecks.symmetryMain s

example {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) (hq : 2 ≤ k * β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, 0 < N → p.eval (N : ℝ) = Analytic.momentSO N k β) ∧
      (∀ N : ℕ, 0 < N → p.eval (N : ℝ) = (Nat.card (Orthogonal.GT N k β) : ℝ)) ∧
      p.natDegree = (k * β) * (2 * (k * β) - 1) - k ∧
      p.leadingCoeff = soVolume hk hβ hq ∧ 0 < soVolume hk hβ hq ∧
      (fun N : ℕ => Analytic.momentSO N k β -
        soVolume hk hβ hq * (N : ℝ) ^ ((k * β) * (2 * (k * β) - 1) - k)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k * β) * (2 * (k * β) - 1) - k - 1)) := by
  exact BaileyKeating.ComparatorChecks.orthogonalCorrectedMain hk hβ hq

end BaileyKeating.ComparatorChecks

#print axioms BaileyKeating.ComparatorChecks.symplecticPolynomial
#print axioms BaileyKeating.ComparatorChecks.orthogonalPolynomial
#print axioms BaileyKeating.ComparatorChecks.symplecticGTCount
#print axioms BaileyKeating.ComparatorChecks.symplecticPrintedCount
#print axioms BaileyKeating.ComparatorChecks.orthogonalGTCount
#print axioms BaileyKeating.ComparatorChecks.orthogonalReducedCount
#print axioms BaileyKeating.ComparatorChecks.orthogonalExceptional
#print axioms BaileyKeating.ComparatorChecks.symplecticMain
#print axioms BaileyKeating.ComparatorChecks.symmetryCount
#print axioms BaileyKeating.ComparatorChecks.symmetryProduct
#print axioms BaileyKeating.ComparatorChecks.symmetryMain
#print axioms BaileyKeating.ComparatorChecks.orthogonalCorrectedMain
