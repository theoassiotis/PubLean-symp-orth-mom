import BaileyKeating.OrthogonalHaarCharacterIdentity
import BaileyKeating.OrthogonalRepeatedPhases
import BaileyKeating.OrthogonalExceptionalCount
import BaileyKeating.OrthogonalZeroRank

/-! # The actual orthogonal Haar moment and the literal signed GT count

Repeated phases specialize the characteristic-product identity to the source
Fourier generating function. Angular integration then gives Proposition 5.1;
the existing exceptional pattern count gives Proposition 5.2 at positive rank.
-/
noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

/-- The analytic and literal signed-pattern generating functions agree pointwise. -/
theorem jointHaarGeneratingSO_eq_patternGenerating (N k β : ℕ) (θ : Fin k → Angle) :
    jointHaarGeneratingSO N k β θ=Orthogonal.patternGenerating N k β θ := by
  rw [jointHaarGeneratingSO_eq_repeatedAverage,averageCharacteristicProductSO_eq_rectangle,
    prod_repeatedPhaseParameters,one_pow,one_mul,
    Orthogonal.rectangularOrthogonalSchur_repeatedPhases]

/-- Proposition 5.1, including the coincident-top rank-zero boundary. -/
theorem momentSO_complex_eq_gt_count (N k β : ℕ) :
    (momentSO N k β : ℂ)=(Nat.card (Orthogonal.GT N k β) : ℂ) := by
  rw [momentSO_eq_jointHaar]
  simp_rw [jointHaarGeneratingSO_eq_patternGenerating]
  exact Orthogonal.integral_patternGenerating N k β

/-- The original real Haar moment equals the literal constrained signed GT count. -/
theorem momentSO_eq_gt_count (N k β : ℕ) :
    momentSO N k β=(Nat.card (Orthogonal.GT N k β) : ℝ) := by
  exact_mod_cast momentSO_complex_eq_gt_count N k β

/-- Proposition 5.2: the exceptional actual Haar moment at positive rank. -/
theorem momentSO_one_one (N : ℕ) (hN : 0 < N) :
    momentSO N 1 1=2*((N : ℝ)+1) := by
  rw [momentSO_eq_gt_count,Orthogonal.card_gt_one_one N hN]
  push_cast
  rfl

/-- The rank-zero top union is counted once, so the positive-rank formula extrapolates to two there. -/
theorem momentSO_one_one_all_ranks (N : ℕ) :
    momentSO N 1 1=if N=0 then 1 else 2*((N : ℝ)+1) := by
  split_ifs with h
  · subst N
    exact momentSO_zero_rank 1 1
  · exact momentSO_one_one N (Nat.pos_of_ne_zero h)

/-- The actual moment also decomposes into the source sign sectors. -/
theorem momentSO_eq_sum_signSector_counts (N k β : ℕ) :
    momentSO N k β=
      ∑ ε : Fin (2*(k*β)) → Bool,(Nat.card (Orthogonal.SignSector N k β ε) : ℝ) := by
  rw [momentSO_eq_gt_count,Orthogonal.card_gt_eq_sum_signSectors,Nat.cast_sum]
end BaileyKeating.Analytic
