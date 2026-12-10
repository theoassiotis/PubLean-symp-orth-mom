import BaileyKeating.PrincipalRectangleCount
import BaileyKeating.SymplecticHaarCharacterIdentity
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Exact product for the symplectic characteristic moment at one -/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset TypeC

def momentPolynomial (m : ℕ) : ℚ[X] :=
  (∏ i : Fin m, C ((descendingRate m i : ℚ)⁻¹)*(X+C (descendingRate m i : ℚ)))*
    ∏ i,∏ j∈Ioi i,C (((descendingRate m i+descendingRate m j : ℕ) : ℚ)⁻¹)*
      (C 2*X+C ((descendingRate m i+descendingRate m j : ℕ) : ℚ))

theorem momentPolynomial_eval (m : ℕ) (x : ℚ) :
    (momentPolynomial m).eval x=
      (∏ i : Fin m,(x+descendingRate m i)/(descendingRate m i))*
        ∏ i,∏ j∈Ioi i,(2*x+descendingRate m i+descendingRate m j)/
          (descendingRate m i+descendingRate m j : ℕ) := by
  simp only [momentPolynomial,eval_mul,eval_prod,eval_C,eval_add,eval_X,Nat.cast_add,div_eq_mul_inv]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    ring
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    ring

theorem principalLeading_ratio (N m : ℕ) :
    principalLeading (fun i => N+descendingRate m i)/principalLeading (descendingRate m)=
      (momentPolynomial m).eval (N : ℚ) := by
  rw [momentPolynomial_eval]
  unfold principalLeading
  rw [mul_div_mul_comm,← Finset.prod_div_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hρ : (descendingRate m i : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (descendingRate_pos m i))
    push_cast
    field_simp
  · simp_rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    have hd : descendingRate m j<descendingRate m i := descendingRate_strict i j (Finset.mem_Ioi.mp hj)
    have hdiff : ((descendingRate m i-descendingRate m j : ℕ) : ℚ)≠0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hd)
    have hsum : ((descendingRate m i+descendingRate m j : ℕ) : ℚ)≠0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.add_pos_left (descendingRate_pos m i) _)
    rw [Nat.add_sub_add_left]
    push_cast
    field_simp
    ring

theorem rectangular_count_product (N m : ℕ) :
    (Nat.card (TypeC.Pattern (rectangleSignature m N)) : ℚ)=(momentPolynomial m).eval (N : ℚ) := by
  rw [← principalLeading_ratio]
  apply (eq_div_iff (ne_of_gt (principalLeading_descending_pos m))).mpr
  rw [mul_comm]
  exact rectangular_count_principal_identity N m

/-- Literal complex probability-Haar expectation of det(I-g)^s. -/
def momentComplex (N s : ℕ) : ℂ := Analytic.averageCharacteristicProduct N s (fun _ => 1)

def moment (N s : ℕ) : ℝ := (momentComplex N s).re

theorem momentComplex_eq_integral (N s : ℕ) :
    momentComplex N s=∫ g : Analytic.Sp N,Analytic.charDet g 1^s ∂Analytic.spHaar N := by
  simp only [momentComplex,Analytic.averageCharacteristicProduct,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem momentComplex_eq_count (N s : ℕ) :
    momentComplex N s=(Nat.card (TypeC.Pattern (rectangleSignature s N)) : ℂ) := by
  have h := Analytic.averageCharacteristicProduct_eq_rectangle N s (fun _ => (1 : ℂˣ))
  simp only [Units.val_one] at h
  rw [momentComplex,h,← gtSymplecticSchur_rectangle]
  simp only [Units.val_one,Finset.prod_const_one,one_pow,one_mul,gtSymplecticSchur,patternMonomial,
    one_zpow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]

theorem moment_eq_count (N s : ℕ) :
    moment N s=(Nat.card (TypeC.Pattern (rectangleSignature s N)) : ℝ) := by
  rw [moment,momentComplex_eq_count]
  simp only [Complex.natCast_re]

theorem moment_eq_product (N s : ℕ) :
    moment N s=(((momentPolynomial s).eval (N : ℚ) : ℚ) : ℝ) := by
  rw [moment_eq_count]
  exact_mod_cast rectangular_count_product N s

end BaileyKeating.SymmetryPoint
