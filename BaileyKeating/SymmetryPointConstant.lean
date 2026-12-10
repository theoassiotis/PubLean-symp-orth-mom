import BaileyKeating.SymmetryPointProduct
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.Cast

/-! # The double-factorial leading constant -/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset

theorem prod_Ioi_succ {A : Type*} [CommMonoid A] (m : ℕ) (f : Fin (m+1) → Fin (m+1) → A) :
    (∏ i,∏ j∈Ioi i,f i j)=(∏ j : Fin m,f 0 j.succ)*∏ i : Fin m,∏ j∈Ioi i,f i.succ j.succ := by
  have h (n : ℕ) (i : Fin n) : Ioi i=Finset.univ.filter (i<·) := by ext j; simp
  simp_rw [h,Finset.prod_filter]
  have hpos (j : Fin m) : (0 : Fin (m+1))<j.succ := by change 0<j.val+1; omega
  rw [Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,Fin.succ_lt_succ_iff,Fin.not_lt_zero,if_false,one_mul,
    hpos,if_true]

def leadingProduct (m : ℕ) : ℚ :=
  (∏ i : Fin m,(descendingRate m i : ℚ)⁻¹)*
    ∏ i,∏ j∈Ioi i,(2 : ℚ)/(descendingRate m i+descendingRate m j : ℕ)

def leadingConstant (s : ℕ) : ℚ :=
  (∏ j∈range s,((2*j+1).doubleFactorial : ℚ))⁻¹

theorem descendingRate_succ (m : ℕ) (i : Fin m) :
    descendingRate (m+1) i.succ=descendingRate m i := by
  unfold descendingRate
  simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub]

theorem leadingProduct_succ (m : ℕ) :
    leadingProduct (m+1)=leadingProduct m*
      (((m+1 : ℕ) : ℚ)⁻¹*∏ j : Fin m,(2 : ℚ)/((m+1)+descendingRate m j)) := by
  unfold leadingProduct
  rw [Fin.prod_univ_succ,prod_Ioi_succ]
  have hz : descendingRate (m+1) 0=m+1 := rfl
  simp only [descendingRate_succ,hz]
  push_cast
  ring

theorem descending_cross_factorial (m : ℕ) :
    m.factorial*((m+1)*∏ j : Fin m,((m+1)+descendingRate m j))=(2*m+1).factorial := by
  have hp : (m+1)*∏ j : Fin m,((m+1)+descendingRate m j)=(m+1).ascFactorial (m+1) := by
    have hr := Equiv.prod_comp (Fin.revPerm : Fin m ≃ Fin m)
      (fun j => (m+1)+descendingRate m j)
    have hs (j : Fin m) : descendingRate m j.rev=j.val+1 := by
      unfold descendingRate
      have := j.isLt
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply,hs] at hr
    rw [← hr,Fin.prod_univ_eq_prod_range (fun j => (m+1)+(j+1)) m]
    rw [Nat.ascFactorial_eq_prod_range]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    exact mul_comm _ _
  rw [hp,Nat.factorial_mul_ascFactorial,show m+(m+1)=2*m+1 by omega]

theorem cross_factor_doubleFactorial (m : ℕ) :
    (((m+1 : ℕ) : ℚ)⁻¹*∏ j : Fin m,(2 : ℚ)/((m+1)+descendingRate m j))=
      ((2*m+1).doubleFactorial : ℚ)⁻¹ := by
  have hf := descending_cross_factorial m
  rw [Nat.factorial_eq_mul_doubleFactorial,Nat.doubleFactorial_two_mul] at hf
  have hq : (m.factorial : ℚ)*((m+1 : ℕ)*(∏ j : Fin m,((m+1)+descendingRate m j)) : ℕ)=
      ((2*m+1).doubleFactorial : ℚ)*(2^m*(m.factorial : ℚ)) := by exact_mod_cast hf
  have hfact : (m.factorial : ℚ)≠0 := by exact_mod_cast m.factorial_ne_zero
  have hden : ((2*m+1).doubleFactorial : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt (Nat.doubleFactorial_pos _)
  have hcross : ((m+1 : ℕ) : ℚ)*(∏ j : Fin m,(((m+1)+descendingRate m j : ℕ) : ℚ))=
      ((2*m+1).doubleFactorial : ℚ)*2^m := by
    apply mul_left_cancel₀ hfact
    push_cast at hq ⊢
    linear_combination hq
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hc' : ((m : ℚ)+1)*(∏ j : Fin m,((m : ℚ)+1+descendingRate m j))=
      ((2*m+1).doubleFactorial : ℚ)*2^m := by
    simpa only [Nat.cast_add,Nat.cast_one] using hcross
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ = (2 : ℚ)^m/(((m : ℚ)+1)*(∏ j : Fin m,((m : ℚ)+1+descendingRate m j))) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [hc']; field_simp

theorem leadingProduct_eq_doubleFactorial (m : ℕ) : leadingProduct m=leadingConstant m := by
  induction m with
  | zero => simp [leadingProduct,leadingConstant]
  | succ m ih =>
    rw [leadingProduct_succ,ih,cross_factor_doubleFactorial]
    simp only [leadingConstant,Finset.prod_range_succ,mul_inv_rev]
    ring

theorem leadingConstant_pos (m : ℕ) : 0<leadingConstant m := by
  apply inv_pos.mpr
  apply Finset.prod_pos
  intro j _
  exact_mod_cast Nat.doubleFactorial_pos (2*j+1)

end BaileyKeating.SymmetryPoint
