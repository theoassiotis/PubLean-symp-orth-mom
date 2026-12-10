import BaileyKeating.FirstSymplecticPolynomial

/-! # Nonzero Fourier coefficients have cutoffs as the rank varies -/

noncomputable section
namespace BaileyKeating
open Finset

abbrev OffsetPattern (N l : ℕ) :=
  {x : {x : Grid // ReducedPattern 2 N x} // x.val 2 0=x.val 0 0+l}

def offsetTriangularEquiv (N l : ℕ) (hl : l≤N) :
    (Σ b : Fin (N-l+1), Fin (b.val+1)) ≃ OffsetPattern N l where
  toFun t := ⟨⟨threeGrid t.2.val (t.1.val+l) (t.2.val+l),
      threeGrid_pattern (by have := t.2.isLt; omega) (by have := t.2.isLt; omega)
        (by have := t.1.isLt; omega)⟩, rfl⟩
  invFun x := ⟨⟨x.val.val 1 0-l, by have := x.val.property.bound 1 0; omega⟩,
    ⟨x.val.val 0 0, by
      change x.val.val 0 0 < x.val.val 1 0-l+1
      have hc : x.val.val 2 0≤x.val.val 1 0 := by
        simpa only [mirror, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] using
          x.val.property.upper_up 0 0 (by omega) (by omega)
      have he := x.property
      omega⟩⟩
  left_inv t := by
    cases t with
    | mk b a =>
      apply Sigma.ext (Fin.ext (by simp))
      apply (Fin.heq_ext_iff (by simp)).mpr
      rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hc : x.val.val 2 0≤x.val.val 1 0 := by
      simpa only [mirror, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] using
        x.val.property.upper_up 0 0 (by omega) (by omega)
    have he := x.property
    change threeGrid (x.val.val 0 0) (x.val.val 1 0-l+l) (x.val.val 0 0+l)=x.val.val
    rw [Nat.sub_add_cancel (by omega), ← he]
    exact reducedPattern_two_eq x.val.property

theorem offsetPattern_isEmpty (N l : ℕ) (hl : N<l) : IsEmpty (OffsetPattern N l) := by
  constructor
  intro x
  have hb := x.val.property.bound 2 0
  have he := x.property
  omega

theorem real_card_offsetPattern (N l : ℕ) :
    (Nat.card (OffsetPattern N l) : ℝ) =
      if l≤N then ((N-l : ℕ)+1 : ℝ)*((N-l : ℕ)+2 : ℝ)/2 else 0 := by
  by_cases hl : l≤N
  · rw [if_pos hl, ← Nat.card_congr (offsetTriangularEquiv N l hl), real_card_triangular]
  · letI := offsetPattern_isEmpty N l (by omega)
    rw [if_neg hl, Nat.card_of_isEmpty, Nat.cast_zero]

theorem threeGrid_frequency (a b c : ℕ) :
    block (threeGrid a b c) 1 1-block (threeGrid a b c) 0 1 = 2*((a : ℤ)-(c : ℤ)) := by
  simp only [block, sum_range_succ, sum_range_zero, Nat.add_zero, zero_add]
  norm_num [weight, rowSum, threeGrid]
  ring

theorem restored_frequency_two {N : ℕ} {y : Grid} (hy : ReducedPattern 2 N y) :
    block (restore 2 N y) 1 1-block (restore 2 N y) 0 1 = 2*((y 0 0 : ℤ)-(y 2 0 : ℤ)) := by
  rw [block_restore (q := 1) hy (by omega), block_restore (q := 1) hy (by omega),
    ← reducedPattern_two_eq hy]
  exact threeGrid_frequency _ _ _

def rectOffsetEquiv (N l : ℕ) :
    {p : Analytic.RectSp N 1 1 // Analytic.frequency p 0 = -2*(l : ℤ)} ≃ OffsetPattern N l :=
  (rectReducedEquiv 2 N).subtypeEquiv (fun p => by
    have h := restored_frequency_two (restrict_valid p.property)
    rw [restore_restrict p.property] at h
    change block p.val 1 1-block p.val 0 1 = _ at h
    change (block p.val 1 1-block p.val 0 1 = -2*(l : ℤ)) ↔ _
    rw [h]
    change 2*((restrict 2 p.val 0 0 : ℤ)-(restrict 2 p.val 2 0 : ℤ)) = -2*(l : ℤ) ↔
      restrict 2 p.val 2 0=restrict 2 p.val 0 0+l
    omega)

/-- Multiplicity of Fourier frequency `-2*l` in the actual rectangular GT sum. -/
def rankTwoFourierMultiplicity (N l : ℕ) : ℝ :=
  Nat.card {p : Analytic.RectSp N 1 1 // Analytic.frequency p 0 = -2*(l : ℤ)}

theorem rankTwoFourierMultiplicity_eq (N l : ℕ) :
    rankTwoFourierMultiplicity N l =
      if l≤N then ((N-l : ℕ)+1 : ℝ)*((N-l : ℕ)+2 : ℝ)/2 else 0 := by
  rw [rankTwoFourierMultiplicity, Nat.card_congr (rectOffsetEquiv N l), real_card_offsetPattern]

end BaileyKeating
