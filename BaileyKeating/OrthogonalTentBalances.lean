import BaileyKeating.OrthogonalRealReducedRegion
import BaileyKeating.SourceInteriorPoint

/-! # Constant orthogonal weights of the odd-width tent array

The unsigned D-type second differences equal one, including both end
weights. Thus every pair of equal-length blocks balances in the positive
sign sector. This supplies an explicit point, not an assumed feasibility
condition.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

theorem tentGrid_row_odd_extended (m j : ℕ) (hj : 2*j≤m+1) (hp : 0<j) :
    realRowSum (tentGrid m) (2*j-1) = (j : ℝ)^2 := by
  have he : (2*j-1+1)/2=j := by omega
  have ht : 2*j-1-1=2*j-2 := by omega
  unfold realRowSum
  rw [he, ht]
  have hs : (∑ l ∈ range j, tentGrid m (2*j-2) l) =
      ∑ l ∈ range j, (((2*j-2 : ℕ) : ℝ)+1-2*(l : ℝ)) := by
    apply sum_congr rfl
    intro l hl
    exact tentGrid_lower m (2*j-2) l (by omega) (by have := mem_range.mp hl; omega)
  rw [hs, sum_linear_profile, Nat.cast_sub (by omega : 2≤2*j)]
  push_cast
  ring

theorem tentGrid_row_reflect (m t : ℕ) (ht : t≤m) :
    realRowSum (tentGrid m) (2*m-t)=realRowSum (tentGrid m) t := by
  rw [← realRowSum_upper (tentGrid_pattern m) ht, tentGrid_row_upperHalf m t ht]

theorem tentGrid_row_outside (m t : ℕ) (ht : 2*m≤t) :
    realRowSum (tentGrid m) t=0 := by
  by_cases hz : t=0
  · rw [hz, realRowSum_zero]
  · unfold realRowSum
    apply sum_eq_zero
    intro j _
    apply tentGrid_padding
    unfold FreeCell
    omega

theorem tentGrid_dWeight_lower (q j : ℕ) (hj : j<q) :
    realRowSum (tentGrid (2*q-1)) (2*j+1)-
        2*realRowSum (tentGrid (2*q-1)) (2*j)+
        realRowSum (tentGrid (2*q-1)) (2*j-1)=1 := by
  rw [show 2*j+1=2*(j+1)-1 by omega,
    tentGrid_row_odd_extended _ (j+1) (by omega) (by omega),
    tentGrid_row_even _ j (by omega)]
  by_cases hz : j=0
  · subst j
    simp [realRowSum_zero]
  · rw [tentGrid_row_odd_extended _ j (by omega) (by omega)]
    push_cast
    ring

/-- Both endpoint weights are included in this identity. -/
theorem tentGrid_dWeight (q j : ℕ) (hj : j<2*q) :
    realRowSum (tentGrid (2*q-1)) (2*j+1)-
        2*realRowSum (tentGrid (2*q-1)) (2*j)+
        realRowSum (tentGrid (2*q-1)) (2*j-1)=1 := by
  by_cases hl : j<q
  · exact tentGrid_dWeight_lower q j hl
  · let n := 2*q-1-j
    have hn : n<q := by dsimp [n]; omega
    have h := tentGrid_dWeight_lower q n hn
    have he : 2*q-1-n=j := by dsimp [n]; omega
    by_cases hz : n=0
    · have hj' : j=2*q-1 := by omega
      rw [hz] at h
      simp only [Nat.zero_add, Nat.zero_sub, realRowSum_zero,
        mul_zero, sub_zero, add_zero] at h
      have hr := tentGrid_row_reflect (2*q-1) 1 (by omega)
      have hr' : 2*(2*q-1)-1=2*j-1 := by omega
      rw [hr'] at hr
      rw [tentGrid_row_outside _ _ (by omega), tentGrid_row_outside _ _ (by omega), hr, h]
      norm_num
    · have h₁ := tentGrid_row_reflect (2*q-1) (2*n-1) (by omega)
      have h₂ := tentGrid_row_reflect (2*q-1) (2*n) (by omega)
      have h₃ := tentGrid_row_reflect (2*q-1) (2*n+1) (by omega)
      have e₁ : 2*(2*q-1)-(2*n-1)=2*j+1 := by omega
      have e₂ : 2*(2*q-1)-2*n=2*j := by omega
      have e₃ : 2*(2*q-1)-(2*n+1)=2*j-1 := by omega
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [e₃] at h₃
      rw [h₁, h₂, h₃]
      linarith only [h]

@[simp] theorem positive_sectorSign {m : ℕ} (i : Fin m) :
    sectorSign (fun _ => false) i=1 := rfl

@[simp] theorem positive_previousSectorSign {m : ℕ} (i : Fin m) :
    previousSectorSign (fun _ => false) i=1 := by
  unfold previousSectorSign
  split_ifs <;> rfl

theorem tentGrid_positive_sectorWeight (q : ℕ) (i : Fin (2*q)) :
    realReducedSectorWeight (fun _ => false) (tentGrid (2*q-1)) i=1 := by
  simp only [realReducedSectorWeight,positive_sectorSign,positive_previousSectorSign,
    Int.cast_one,one_mul]
  exact tentGrid_dWeight q i.val i.isLt

theorem tentGrid_positive_sectorBalanced (k β : ℕ) :
    RealReducedSectorBalanced k β (fun _ => false) (tentGrid (2*(k*β)-1)) := by
  have hb (a : ℕ) (ha : a+β≤2*(k*β)) :
      realReducedSectorBlock (m := 2*(k*β)) (fun _ => false) (tentGrid (2*(k*β)-1)) a β=(β : ℝ) := by
    unfold realReducedSectorBlock
    have he : ∀ t∈range β,a+t<2*(k*β) := by
      intro t ht
      have := mem_range.mp ht
      omega
    calc
      _ = ∑ t ∈ range β, (1 : ℝ) := by
        apply sum_congr rfl
        intro t ht
        rw [dif_pos (he t ht), tentGrid_positive_sectorWeight]
      _ = (β : ℝ) := by simp
  intro i
  rw [hb _ (by have := Nat.mul_le_mul_right β i.isLt; nlinarith),
    hb _ (by have := Nat.mul_le_mul_right β i.isLt; nlinarith)]

theorem tentUnitVector_positive_sectorBalanced (k β : ℕ) :
    RealReducedSectorBalanced k β (fun _ => false)
      (extendCellVector (tentUnitVector (2*(k*β)-1))) := by
  rw [extend_tentUnitVector]
  have h := (tentGrid_positive_sectorBalanced k β).linear
    (tentGrid_positive_sectorBalanced k β) (((2*(k*β)-1 : ℕ) : ℝ)+1)⁻¹ 0
  simpa only [zero_smul, add_zero] using h

end BaileyKeating.Orthogonal
