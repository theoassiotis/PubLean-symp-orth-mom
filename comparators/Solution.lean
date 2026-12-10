import ComparatorObjects
import BaileyKeating.SymplecticMainTheorem
import BaileyKeating.GeneralOrthogonalPolynomiality
import BaileyKeating.SymmetryPointAsymptotic

noncomputable section

namespace BaileyKeating.ComparatorChecks

open Polynomial Filter Asymptotics MeasureTheory
open scoped BigOperators

theorem symplecticPolynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ,
      Analytic.momentSp N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) := by
  exact Polynomiality.momentSp_polynomial k β

theorem orthogonalPolynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∀ N : ℕ, 0 < N →
      Analytic.momentSO N k β = ((p.eval (N : ℚ) : ℚ) : ℝ) := by
  exact Polynomiality.momentSO_polynomial_pos k β

theorem symplecticGTCount (N k β : ℕ) :
    (Analytic.momentSp N k β : ℂ) = (Nat.card (GTSp N k β) : ℂ) := by
  exact Analytic.momentSp_complex_eq_gt_count N k β

theorem symplecticPrintedCount (N k β : ℕ) :
    Analytic.momentSp N k β = (Nat.card (PrintedISp N k β) : ℝ) := by
  exact Analytic.momentSp_eq_printed_count N k β

theorem orthogonalGTCount (N k β : ℕ) :
    Analytic.momentSO N k β = (Nat.card (Orthogonal.GT N k β) : ℝ) := by
  exact Analytic.momentSO_eq_gt_count N k β

theorem orthogonalReducedCount (N k β : ℕ) :
    Analytic.momentSO N k β =
      ∑ ε : Fin (2 * (k * β)) → Bool, (Nat.card (reducedSector N k β ε) : ℝ) := by
  exact Orthogonal.momentSO_eq_sum_reducedSector_counts N k β

theorem orthogonalExceptional (N : ℕ) :
    Analytic.momentSO N 1 1 = if N = 0 then 1 else 2 * ((N : ℝ) + 1) := by
  exact Analytic.momentSO_one_one_all_ranks N

theorem symplecticMain {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N k β) ∧
      (∀ N : ℕ, p.eval (N : ℝ) = (Nat.card (PrintedISp N k β) : ℝ)) ∧
      p.natDegree = (k * β) * (2 * (k * β) + 1) - k ∧
      p.leadingCoeff = spVolume hk hβ ∧ 0 < spVolume hk hβ ∧
      (fun N : ℕ => Analytic.momentSp N k β -
        spVolume hk hβ * (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ ((k * β) * (2 * (k * β) + 1) - k - 1)) := by
  exact symplectic_main_theorem hk hβ

theorem symmetryCount (N s : ℕ) :
    symmetryIntegral N s = (Nat.card (TypeC.Pattern (symmetryRectangle s N)) : ℂ) := by
  exact (SymmetryPoint.momentComplex_eq_integral N s).symm.trans
    (SymmetryPoint.momentComplex_eq_count N s)

theorem symmetryProduct (N s : ℕ) :
    (symmetryIntegral N s).re =
      (((∏ i : Fin s, ((N : ℚ) + (s - i.val : ℕ)) / (s - i.val : ℕ)) *
        ∏ i : Fin s, ∏ j ∈ Finset.Ioi i,
          (2 * (N : ℚ) + (s - i.val : ℕ) + (s - j.val : ℕ)) /
            ((s - i.val + (s - j.val) : ℕ) : ℚ) : ℚ) : ℝ) := by
  have h : (symmetryIntegral N s).re = SymmetryPoint.moment N s :=
    congrArg Complex.re (SymmetryPoint.momentComplex_eq_integral N s).symm
  rw [h, SymmetryPoint.moment_eq_product, SymmetryPoint.momentPolynomial_eval]
  rfl

theorem symmetryMain (s : ℕ) :
    ∃ p : ℝ[X],
      (∀ N : ℕ, p.eval (N : ℝ) = (symmetryIntegral N s).re) ∧
      p.natDegree = s * (s + 1) / 2 ∧ p.leadingCoeff = symmetryConstant s ∧
      volume (symmetryUnitRegion s) = ENNReal.ofReal (symmetryConstant s) ∧
      (fun N : ℕ => (symmetryIntegral N s).re -
        symmetryConstant s * (N : ℝ) ^ (s * (s + 1) / 2)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ (s * (s + 1) / 2 - 1)) := by
  refine ⟨SymmetryPoint.realMomentPolynomial s, ?_⟩
  obtain ⟨_, hEval, hDegree, hCoeff, hVolume, hError⟩ :=
    SymmetryPoint.symmetry_point_main_theorem s
  have hIntegral (N : ℕ) : (symmetryIntegral N s).re = SymmetryPoint.moment N s :=
    congrArg Complex.re (SymmetryPoint.momentComplex_eq_integral N s).symm
  simpa only [hIntegral, symmetryConstant, ← SymmetryPoint.leadingConstant_cast] using
    And.intro hEval (And.intro hDegree (And.intro hCoeff (And.intro hVolume hError)))

end BaileyKeating.ComparatorChecks
