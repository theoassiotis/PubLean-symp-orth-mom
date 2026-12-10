import BaileyKeating.HaarMomentEvenRayExpansion

/-! # Explicit finite witnesses for the regularized phase expansion -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality
open Polynomial Finset

theorem evenRaySpan_finite_expansion {k : ℕ} {f : ℕ → OrderedLaurent k}
    (hf : f ∈ evenRaySpan k) :
    ∃ (ι : Type) (s : Finset ι) (R : ι → PhaseCoefficientRing k)
      (v : ι → Fin k → ℤ) (p : ι → ℚ[X]),
      (∀ j ∈ s, ∀ i, Even (v j i)) ∧
        ∀ N, f N = ∑ j ∈ s, evenRayTerm k (R j) (v j) (p j) N := by
  classical
  obtain ⟨c,hc⟩ := (Finsupp.mem_span_iff_linearCombination ℚ (evenRayGenerators k) f).mp hf
  have hg (g : evenRayGenerators k) := g.property
  choose R v p hv hp using hg
  refine ⟨evenRayGenerators k,c.support,R,v,(fun g => C (c g)*p g),fun g _ => hv g,fun N => ?_⟩
  have hN := congrFun hc N
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply] at hN
  rw [← hN]
  apply Finset.sum_congr rfl
  intro g _
  change c g • (g.val N) = _
  rw [hp g]
  simp only [evenRayTerm,eval_mul,eval_C,map_mul,Algebra.smul_def]
  have hs : algebraMap ℚ (OrderedLaurent k) (c g) = orderedScalar k (c g) :=
    congrArg (fun h : ℚ →+* OrderedLaurent k => h (c g)) (Subsingleton.elim _ _)
  rw [hs]
  ring

/-- A finite expansion of the actual regularized rectangular expression,
with fixed phase-ring coefficients and even moving exponent vectors. -/
theorem phaseRectangleSequence_finite_expansion {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    ∃ (ι : Type) (s : Finset ι) (R : ι → PhaseCoefficientRing k)
      (v : ι → Fin k → ℤ) (p : ι → ℚ[X]),
      (∀ j ∈ s, ∀ i, Even (v j i)) ∧
        ∀ N, phaseRectangleSequence block sign N =
          ∑ j ∈ s, evenRayTerm k (R j) (v j) (p j) N :=
  evenRaySpan_finite_expansion (phaseRectangleSequence_mem_evenRaySpan block sign)

/-- Exact finite polynomial-weighted even-ray formula for the source's
original probability-Haar moment, valid at every natural rank. -/
theorem momentSp_finite_even_ray_expansion (k β : ℕ) :
    ∃ (ι : Type) (s : Finset ι) (R : ι → PhaseCoefficientRing k)
      (v : ι → Fin k → ℤ) (p : ι → ℚ[X]),
      (∀ j ∈ s, ∀ i, Even (v j i)) ∧ ∀ N : ℕ,
      BaileyKeating.Analytic.momentSp N k β =
        ((∑ j ∈ s, (p j).eval (N : ℚ) *
          orderedConstantTerm k
            (orderedMonomial k (fun i => (N : ℤ)*v j i) 1*orderedPhaseEmbedding k (R j)) : ℚ) : ℝ) := by
  obtain ⟨ι,s,R,v,p,hv,hp⟩ := evenRaySpan_finite_expansion (formal_repeated_rectangle_evenRaySpan k β)
  refine ⟨ι,s,R,v,p,hv,fun N => ?_⟩
  have h := congrArg (orderedConstantTerm k) (hp N)
  rw [formal_repeated_rectangle_constantTerm] at h
  unfold orderedConstantTerm at h
  rw [orderedCoeff_sum] at h
  simp only [evenRayTerm,orderedCoeff_scalar_mul] at h
  change (Nat.card (GTSp N k β) : ℚ) =
    ∑ j ∈ s, (p j).eval (N : ℚ)*orderedConstantTerm k _ at h
  rw [← h,BaileyKeating.Analytic.momentSp_eq_printed_count,← printed_count_eq]
  norm_cast

end BaileyKeating.Polynomiality
