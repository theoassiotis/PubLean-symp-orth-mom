import BaileyKeating.OrthogonalPhaseRectangle
import BaileyKeating.HaarMomentEvenRayExpansion
import BaileyKeating.OrthogonalHaarCount

/-! # A rational polynomial tail for the original orthogonal Haar moment

The finite even-ray expansion is connected to the literal signed GT
patterns by exact zero-frequency extraction. No interpolation, genericity,
or unproved polynomiality premise enters the result.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace BaileyKeating.Polynomiality
open Polynomial Finset BaileyKeating.Analytic

theorem orthogonal_repeatedUnitTuple_weight {G : Type*} [CommGroup G] {N k β : ℕ}
    (p : Orthogonal.RectangularPatterns (2*(k*β)) N) (u : Fin k → G) :
    (∏ j,repeatedUnitTuple β u j ^ Orthogonal.weight p.val (j.val+1))=
      ∏ i,u i ^ Orthogonal.frequency p i := by
  rw [prod_phaseBlock]
  apply Finset.prod_congr rfl
  intro i _
  simp only [repeatedUnitTuple_apply,Fin.prod_univ_two,Fin.isValue,ite_true,one_ne_zero,if_false,
    phaseBlockEquiv_val,Fin.val_zero,Fin.val_one,add_zero]
  rw [Fin.prod_univ_eq_prod_range (fun t => (u i)⁻¹ ^ Orthogonal.weight p.val (2*i.val*β+t+1)) β,
    Fin.prod_univ_eq_prod_range (fun t => u i ^ Orthogonal.weight p.val ((2*i.val+1)*β+t+1)) β]
  simp_rw [inv_zpow,← zpow_neg]
  rw [prod_zpow_eq_sum,prod_zpow_eq_sum,← zpow_add]
  congr 1
  simp only [Orthogonal.frequency,Orthogonal.block,Finset.sum_neg_distrib]
  ring

theorem orthogonal_formal_pattern_monomial {N k β : ℕ}
    (p : Orthogonal.RectangularPatterns (2*(k*β)) N) :
    orderedPhaseEmbedding k
      (∏ j,((repeatedUnitTuple β (phaseVariableUnit k) j ^ Orthogonal.weight p.val (j.val+1) :
        (PhaseCoefficientRing k)ˣ) : PhaseCoefficientRing k))=
      orderedMonomial k (Orthogonal.frequency p) 1 := by
  change orderedPhaseEmbedding k (∏ j,Units.coeHom (PhaseCoefficientRing k)
    (repeatedUnitTuple β (phaseVariableUnit k) j ^ Orthogonal.weight p.val (j.val+1)))=_
  rw [← map_prod (Units.coeHom (PhaseCoefficientRing k)),orthogonal_repeatedUnitTuple_weight,
    map_prod,map_prod]
  simp only [Units.coeHom_apply,map_phaseUnit_zpow]
  rw [orderedMonomial_prod]
  congr 1
  funext i
  simp

theorem orthogonal_formal_repeated_rectangle (N k β : ℕ) :
    orderedPhaseEmbedding k (Orthogonal.rectangleUnitSum N (repeatedUnitTuple β (phaseVariableUnit k)))=
      ∑ p : Orthogonal.RectangularPatterns (2*(k*β)) N,orderedMonomial k (Orthogonal.frequency p) 1 := by
  have hp : (∏ j,(repeatedUnitTuple (G := (PhaseCoefficientRing k)ˣ) β (phaseVariableUnit k) j :
      PhaseCoefficientRing k))=1 := by
    change (∏ j,Units.coeHom (PhaseCoefficientRing k) (repeatedUnitTuple β (phaseVariableUnit k) j))=1
    rw [← map_prod (Units.coeHom (PhaseCoefficientRing k)),prod_repeatedUnitTuple,map_one]
  rw [Orthogonal.rectangleUnitSum,hp,one_pow,one_mul,map_sum]
  exact Finset.sum_congr rfl (fun p _ => orthogonal_formal_pattern_monomial p)

theorem orthogonal_formal_repeated_rectangle_constantTerm (N k β : ℕ) :
    orderedConstantTerm k (orderedPhaseEmbedding k
      (Orthogonal.rectangleUnitSum N (repeatedUnitTuple β (phaseVariableUnit k))))=
      (Nat.card (Orthogonal.GT N k β) : ℚ) := by
  classical
  rw [orthogonal_formal_repeated_rectangle]
  unfold orderedConstantTerm
  rw [orderedCoeff_sum]
  simp only [orderedCoeff_monomial]
  have he (p : Orthogonal.RectangularPatterns (2*(k*β)) N) :
      ((fun _ : Fin k => (0 : ℤ))=Orthogonal.frequency p) ↔ Orthogonal.Balanced k β p.val := by
    rw [Orthogonal.balanced_iff_frequency_zero p]
    exact ⟨fun h i => (congrFun h i).symm,fun h => (funext h).symm⟩
  simp_rw [he]
  rw [Nat.card_eq_fintype_card]
  change (∑ p : Orthogonal.RectangularPatterns (2*(k*β)) N,
    if Orthogonal.Balanced k β p.val then (1 : ℚ) else 0)=
    (Fintype.card {p : Orthogonal.RectangularPatterns (2*(k*β)) N // Orthogonal.Balanced k β p.val} : ℚ)
  rw [Fintype.card_subtype]
  exact sum_boole _ _

theorem orthogonal_formal_repeated_rectangle_evenRaySpan (k β : ℕ) :
    (fun N => orderedPhaseEmbedding k
      (Orthogonal.rectangleUnitSum (N+1) (repeatedUnitTuple β (phaseVariableUnit k)))) ∈ evenRaySpan k := by
  let block := fun j : Fin (2*(k*β)) => ((phaseBlockEquiv k β).symm j).1.1
  let sign := fun j : Fin (2*(k*β)) => decide (((phaseBlockEquiv k β).symm j).1.2=0)
  have h := orthogonalPhaseRectangleSequence_mem_evenRaySpan block sign
  change (fun N => orderedPhaseEmbedding k (Orthogonal.rectangleUnitSum (N+1)
    (fun j => signedPhaseUnit k (block j) (sign j)))) ∈ evenRaySpan k at h
  have hnodes : (fun j => signedPhaseUnit k (block j) (sign j))=repeatedUnitTuple β (phaseVariableUnit k) := by
    funext j
    simp [repeatedUnitTuple,signedPhaseUnit,block,sign]
  rw [hnodes] at h
  exact h

/-- The original probability-Haar moment agrees with one rational polynomial
at every sufficiently large natural rank, for arbitrary k and beta. -/
theorem momentSO_eventually_polynomial (k β : ℕ) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B≤N →
      momentSO N k β=((p.eval (N : ℚ) : ℚ) : ℝ) := by
  obtain ⟨p,hp⟩ := evenRaySpan_constantTerm (orthogonal_formal_repeated_rectangle_evenRaySpan k β)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 hp
  refine ⟨p.comp (X-1),B+1,?_⟩
  intro N hN
  have he := hB (N-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤N),orthogonal_formal_repeated_rectangle_constantTerm] at he
  rw [momentSO_eq_gt_count]
  have hev : (p.comp (X-1)).eval (N : ℚ)=p.eval ((N-1 : ℕ) : ℚ) := by
    rw [eval_comp,eval_sub,eval_X,eval_one,Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
  rw [hev]
  exact_mod_cast he

end BaileyKeating.Polynomiality
