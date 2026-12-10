import BaileyKeating.SymplecticHaarCount

/-! # Exact three-coordinate arrays at `(k,beta)=(1,1)` -/

noncomputable section
namespace BaileyKeating
open Finset

def threeGrid (a b c : ℕ) : Grid := fun r j =>
  if j=0 then if r=0 then a else if r=1 then b else if r=2 then c else 0 else 0

@[simp] theorem threeGrid_zero (a b c : ℕ) : threeGrid a b c 0 0 = a := rfl
@[simp] theorem threeGrid_one (a b c : ℕ) : threeGrid a b c 1 0 = b := rfl
@[simp] theorem threeGrid_two (a b c : ℕ) : threeGrid a b c 2 0 = c := rfl

theorem threeGrid_pattern {N a b c : ℕ} (ha : a≤b) (hc : c≤b) (hb : b≤N) :
    ReducedPattern 2 N (threeGrid a b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j h
    unfold FreeCell at h
    have hz : j≠0 ∨ (r≠0 ∧ r≠1 ∧ r≠2) := by omega
    rcases hz with hz | ⟨h0, h1, h2⟩ <;> simp [threeGrid, *]
  · intro r j
    by_cases hj : j=0
    · subst j
      simp only [threeGrid, if_true]
      split_ifs <;> omega
    · simp only [threeGrid, if_neg hj]
      exact Nat.zero_le N
  · intro r j hr hj
    have er : r=0 := by omega
    have ej : j=0 := by omega
    subst r; subst j
    exact ha
  · intro r j hr hj
    omega
  · intro r j hr hj
    have er : r=0 := by omega
    have ej : j=0 := by omega
    subst r; subst j
    exact hc
  · intro r j hr hj
    omega

theorem reducedPattern_two_eq {N : ℕ} {x : Grid} (hx : ReducedPattern 2 N x) :
    threeGrid (x 0 0) (x 1 0) (x 2 0) = x := by
  funext r j
  by_cases hj : j=0
  · subst j
    by_cases h0 : r=0
    · subst r; rfl
    · by_cases h1 : r=1
      · subst r; rfl
      · by_cases h2 : r=2
        · subst r; rfl
        · rw [hx.padding r 0 (by unfold FreeCell; omega)]
          simp [threeGrid, h0, h1, h2]
  · rw [hx.padding r j (by unfold FreeCell; omega)]
    simp [threeGrid, hj]

theorem threeGrid_balance (a b c : ℕ) :
    Balanced 1 1 (threeGrid a b c) ↔ a=c := by
  simp [Balanced, block, weight, rowSum, threeGrid]
  omega

def ThreeIndex (N : ℕ) := Σ b : Fin (N+1), Fin (b.val+1) × Fin (b.val+1)

deriving instance Fintype, DecidableEq for ThreeIndex

def threeReducedEquiv (N : ℕ) : ThreeIndex N ≃ {x : Grid // ReducedPattern 2 N x} where
  toFun t := ⟨threeGrid t.2.1.val t.1.val t.2.2.val,
    threeGrid_pattern (by have := t.2.1.isLt; omega) (by have := t.2.2.isLt; omega)
      (by have := t.1.isLt; omega)⟩
  invFun x := ⟨⟨x.val 1 0, by have := x.property.bound 1 0; omega⟩,
    ⟨⟨x.val 0 0, by
      change x.val 0 0 < x.val 1 0+1
      exact Nat.lt_succ_of_le (x.property.lower_up 0 0 (by omega) (by omega))⟩,
      ⟨x.val 2 0, by
        change x.val 2 0 < x.val 1 0+1
        apply Nat.lt_succ_of_le
        simpa only [mirror, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] using
          x.property.upper_up 0 0 (by omega) (by omega)⟩⟩⟩
  left_inv t := by cases t; rfl
  right_inv x := Subtype.ext (reducedPattern_two_eq x.property)

/-- The balanced three-coordinate arrays are exactly the triangular pairs `a<=b<=N`. -/
def triangularISpEquiv (N : ℕ) :
    (Σ b : Fin (N+1), Fin (b.val+1)) ≃ ISp N 1 1 where
  toFun t := ⟨⟨threeGrid t.2.val t.1.val t.2.val,
    threeGrid_pattern (by have := t.2.isLt; omega) (by have := t.2.isLt; omega)
      (by have := t.1.isLt; omega)⟩, (threeGrid_balance _ _ _).mpr rfl⟩
  invFun x := ⟨⟨x.val.val 1 0, by have := x.val.property.bound 1 0; omega⟩,
    ⟨x.val.val 0 0, by
      change x.val.val 0 0 < x.val.val 1 0+1
      exact Nat.lt_succ_of_le (x.val.property.lower_up 0 0 (by omega) (by omega))⟩⟩
  left_inv t := by cases t; rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hx := reducedPattern_two_eq x.val.property
    have hb := x.property
    change Balanced 1 1 x.val.val at hb
    rw [← hx, threeGrid_balance] at hb
    change threeGrid (x.val.val 0 0) (x.val.val 1 0) (x.val.val 0 0) = x.val.val
    simpa only [hb] using hx

end BaileyKeating
