import BaileyKeating.FormalRectangleCollision
import Mathlib.Algebra.Polynomial.Div

/-! # The first nonzero principal-specialization coefficient

All factors are ordinary polynomials in t, with base 1+t. Equal exponents
are not divided out: the exact power of t and its residual are explicit.
-/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset

def geometricJet (n : ℕ) : ℚ[X] := (((1+X : ℚ[X])^n-1)).divX

theorem power_sub_one_factor (n : ℕ) :
    (1+X : ℚ[X])^n-1=X*geometricJet n := by
  have h := Polynomial.X_mul_divX_add ((1+X : ℚ[X])^n-1)
  have hz : (((1+X : ℚ[X])^n-1).coeff 0)=0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_sub,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,sub_self]
  simpa only [hz,C_0,add_zero] using h.symm

@[simp] theorem geometricJet_eval_zero (n : ℕ) : (geometricJet n).eval 0=(n : ℚ) := by
  rw [← coeff_zero_eq_eval_zero,geometricJet,coeff_divX,coeff_sub]
  simp only [zero_add,coeff_one_add_X_pow,coeff_one,Nat.one_ne_zero,if_false,sub_zero,Nat.choose_one_right]

theorem power_difference_factor (a b : ℕ) (hab : b≤a) :
    (1+X : ℚ[X])^a-(1+X)^b=X*((1+X)^b*geometricJet (a-b)) := by
  have hpow : (1+X : ℚ[X])^a=(1+X)^b*(1+X)^(a-b) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  calc
    _ = (1+X : ℚ[X])^b*((1+X)^(a-b)-1) := by rw [hpow]; ring
    _ = _ := by rw [power_sub_one_factor]; ring

def principalDenominator {m : ℕ} (d : Fin m → ℕ) : ℚ[X] :=
  TypeC.clearedWeylDenominator (fun i => (1+X)^d i)

def principalOrder (m : ℕ) : ℕ := m+∑ i : Fin m,∑ _j ∈ Ioi i,2

def principalResidual {m : ℕ} (d : Fin m → ℕ) : ℚ[X] :=
  (∏ i,geometricJet (2*d i))*
    ∏ i,∏ j∈Ioi i,(1+X)^d j*geometricJet (d i-d j)*geometricJet (d i+d j)

def principalLeading {m : ℕ} (d : Fin m → ℕ) : ℚ :=
  (∏ i,((2*d i : ℕ) : ℚ))*∏ i,∏ j∈Ioi i,((d i-d j : ℕ) : ℚ)*(d i+d j : ℕ)

theorem principalDenominator_factor {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i j,i<j → d j≤d i) :
    principalDenominator d=X^principalOrder m*principalResidual d := by

  have hp (i j : Fin m) (hij : j∈Ioi i) :
      ((1+X : ℚ[X])^d i-(1+X)^d j)*((1+X)^d i*(1+X)^d j-1)=
        X^2*((1+X)^d j*geometricJet (d i-d j)*geometricJet (d i+d j)) := by
    rw [power_difference_factor _ _ (hd i j (Finset.mem_Ioi.mp hij)),← pow_add,power_sub_one_factor]
    ring
  have he : (∏ i : Fin m,∏ j∈Ioi i,
      ((1+X : ℚ[X])^d i-(1+X)^d j)*((1+X)^d i*(1+X)^d j-1))=
      X^(∑ i : Fin m,∑ _j∈Ioi i,2)*
        ∏ i,∏ j∈Ioi i,(1+X)^d j*geometricJet (d i-d j)*geometricJet (d i+d j) := by
    simp_rw [Finset.prod_congr rfl (fun j hj => hp _ j hj),Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hs : (∏ i : Fin m,(((1+X : ℚ[X])^d i)^2-1))=
      X^m*∏ i,geometricJet (2*d i) := by
    simp_rw [← pow_mul,show ∀ i : Fin m,d i*2=2*d i by intro i; omega,
      power_sub_one_factor,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  unfold principalDenominator TypeC.clearedWeylDenominator principalResidual principalOrder
  rw [hs,he,pow_add]
  ring

theorem principalResidual_eval_zero {m : ℕ} (d : Fin m → ℕ) :
    (principalResidual d).eval 0=principalLeading d := by
  simp only [principalResidual,principalLeading,eval_mul,eval_prod,eval_pow,eval_add,eval_one,
    eval_X,add_zero,one_pow,one_mul,geometricJet_eval_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]

def descendingRate (m : ℕ) (i : Fin m) : ℕ := m-i.val

theorem descendingRate_pos (m : ℕ) (i : Fin m) : 0<descendingRate m i := by
  have := i.isLt
  unfold descendingRate
  omega

theorem descendingRate_strict {m : ℕ} (i j : Fin m) (hij : i<j) :
    descendingRate m j<descendingRate m i := by
  have := i.isLt
  have := j.isLt
  change i.val<j.val at hij
  unfold descendingRate
  omega

theorem principalLeading_descending_pos (m : ℕ) : 0<principalLeading (descendingRate m) := by
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.mul_pos (by decide : 0<2) (descendingRate_pos m i)
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    apply mul_pos
    · exact_mod_cast Nat.sub_pos_of_lt (descendingRate_strict i j (Finset.mem_Ioi.mp hj))
    · exact_mod_cast Nat.add_pos_left (descendingRate_pos m i) _

end BaileyKeating.SymmetryPoint
