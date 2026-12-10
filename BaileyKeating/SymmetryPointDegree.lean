import BaileyKeating.SymmetryPointConstant
import BaileyKeating.OrthogonalReducedCellCardinality
import BaileyKeating.PolynomialGrowthIdentification

/-! # Exact degree and leading coefficient of the symmetry-point polynomial -/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset

def rootDegree (s : ℕ) : ℕ := s+∑ i : Fin s,(Ioi i).card

theorem rootDegree_twice (s : ℕ) : 2*rootDegree s=s*(s+1) := by
  have hsum (m : ℕ) : (∑ i : Fin (m+1),(Ioi i).card)=m+∑ i : Fin m,(Ioi i).card := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.card_Ioi,Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    omega
  induction s with
  | zero => simp [rootDegree]
  | succ s ih =>
    unfold rootDegree at *
    rw [hsum]
    nlinarith only [ih]

theorem rootDegree_eq (s : ℕ) : rootDegree s=s*(s+1)/2 := by
  have h := rootDegree_twice s
  omega

theorem card_reducedCell_general (s : ℕ) : Fintype.card (ReducedCell s)=rootDegree s := by
  have hr := rootDegree_twice s
  rcases Nat.even_or_odd s with ⟨q,hq⟩ | ⟨q,hq⟩
  · have hs : s=2*q := by omega
    rw [hs,card_reducedCell_even]
    rw [hs] at hr
    nlinarith only [hr]
  · have hs : s=2*(q+1)-1 := by omega
    rw [hs,Orthogonal.card_reducedCell]
    have he : 2*(q+1)-1=2*q+1 := by omega
    rw [hs,he] at hr
    rw [he]
    nlinarith only [hr]

def monicMomentPolynomial (s : ℕ) : ℚ[X] :=
  (∏ i : Fin s,(X+C (descendingRate s i : ℚ)))*
    ∏ i,∏ j∈Ioi i,(X+C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)/2))

theorem monic_monicMomentPolynomial (s : ℕ) : (monicMomentPolynomial s).Monic := by
  apply Monic.mul
  · exact monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)
  · exact monic_prod_of_monic _ _ (fun i _ => monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _))

theorem momentPolynomial_factor (s : ℕ) :
    momentPolynomial s=C (leadingProduct s)*monicMomentPolynomial s := by
  unfold momentPolynomial leadingProduct monicMomentPolynomial
  have hpair (i j : Fin s) :
      C ((((descendingRate s i+descendingRate s j : ℕ) : ℚ))⁻¹)*
        (C 2*X+C ((descendingRate s i+descendingRate s j : ℕ) : ℚ))=
      C ((2 : ℚ)/(descendingRate s i+descendingRate s j : ℕ))*
        (X+C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)/2)) := by
    rw [div_eq_mul_inv,map_mul]
    have hc : C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)/2)*C 2=
        (C ((descendingRate s i+descendingRate s j : ℕ) : ℚ) : ℚ[X]) := by
      rw [← C_mul]
      congr 1
      ring
    calc
      _ = C (2 : ℚ)*C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)⁻¹)*X+
          C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)⁻¹)*
            (C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)/2)*C 2) := by rw [hc]; ring
      _ = _ := by ring
  simp_rw [hpair,Finset.prod_mul_distrib]
  simp only [map_mul,map_prod]
  ring

theorem natDegree_monicMomentPolynomial (s : ℕ) :
    (monicMomentPolynomial s).natDegree=rootDegree s := by
  have hm (i : Fin s) : (X+C (descendingRate s i : ℚ) : ℚ[X]).Monic := monic_X_add_C _
  have hp (i j : Fin s) : (X+C (((descendingRate s i+descendingRate s j : ℕ) : ℚ)/2) : ℚ[X]).Monic := monic_X_add_C _
  unfold monicMomentPolynomial rootDegree
  rw [natDegree_mul]
  · rw [natDegree_prod _ _ (fun i _ => (hm i).ne_zero),natDegree_prod _ _
      (fun i _ => (monic_prod_of_monic _ _ (fun j _ => hp i j)).ne_zero)]
    simp only [natDegree_X_add_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [natDegree_prod _ _ (fun j _ => (hp i j).ne_zero)]
    simp only [natDegree_X_add_C,Finset.sum_const,smul_eq_mul,mul_one]
  · exact (monic_prod_of_monic _ _ (fun i _ => hm i)).ne_zero
  · exact (monic_prod_of_monic _ _ (fun i _ => monic_prod_of_monic _ _ (fun j _ => hp i j))).ne_zero

theorem momentPolynomial_degree_leadingCoeff (s : ℕ) :
    (momentPolynomial s).natDegree=rootDegree s ∧ (momentPolynomial s).leadingCoeff=leadingConstant s := by
  rw [momentPolynomial_factor,leadingProduct_eq_doubleFactorial]
  constructor
  · rw [natDegree_C_mul (ne_of_gt (leadingConstant_pos s)),natDegree_monicMomentPolynomial]
  · rw [leadingCoeff_mul,leadingCoeff_C,(monic_monicMomentPolynomial s).leadingCoeff, mul_one]

end BaileyKeating.SymmetryPoint
