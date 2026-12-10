import BaileyKeating.OrthogonalWeights
import BaileyKeating.OrthogonalMoments

/-! # Rank zero and the coincident orthogonal top-row sectors

At N=0 the two top rows coincide. The pattern carrier is their literal
union and therefore has one zero pattern, agreeing with the actual Haar
moment on SO(0). The positive-rank exceptional formula is kept separate.
-/
noncomputable section
namespace BaileyKeating.Orthogonal

theorem zero_rectPattern (m : ℕ) : RectPattern m 0 false (fun _ _ => 0) := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro r j _
    rfl
  · intro r j _ _
    exact le_rfl
  · intro r j _ _
    exact le_rfl
  · intro r j _ _
    exact le_rfl
  · intro j _
    simp only [Bool.false_eq_true,and_false,if_false,Int.natCast_zero]

theorem zero_balanced (k β : ℕ) : Balanced k β (fun _ _ => 0) := by
  intro i
  simp [block,weight,rowAbsSum,starter]

instance gt_zero_rank_unique (k β : ℕ) : Unique (GT 0 k β) where
  default := ⟨⟨fun _ _ => 0,Or.inl (zero_rectPattern (2*(k*β)))⟩,zero_balanced k β⟩
  uniq p := by
    apply Subtype.ext
    apply Subtype.ext
    funext r j
    have h := rectangular_pattern_bound p.val r j
    change |p.val.val r j| ≤ (0 : ℤ) at h
    exact abs_nonpos_iff.mp h

theorem card_gt_zero_rank (k β : ℕ) : Nat.card (GT 0 k β)=1 := Nat.card_unique

theorem momentSO_zero_rank_eq_gt_count (k β : ℕ) :
    Analytic.momentSO 0 k β=(Nat.card (GT 0 k β) : ℝ) := by
  rw [Analytic.momentSO_zero_rank,card_gt_zero_rank,Nat.cast_one]

end BaileyKeating.Orthogonal
