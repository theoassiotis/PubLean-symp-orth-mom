import BaileyKeating.OrthogonalEventualPolynomiality
import BaileyKeating.OrthogonalVolumeAsymptotic
import BaileyKeating.PolynomialGrowthIdentification
import BaileyKeating.QuasipolynomialCollapse

/-! # Uniqueness and exact degree of the orthogonal polynomial tail

These results identify the polynomial on sufficiently large ranks. They do
not assert agreement at every positive rank. The actual rank-zero moment
cannot be included in a polynomial formula, as the exceptional pair proves.
-/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Filter
open scoped Topology

theorem momentSO_eventually_real_polynomial (k β : ℕ) :
    ∃ p : ℝ[X], ∃ B : ℕ, ∀ N : ℕ, B≤N → p.eval (N : ℝ)=Analytic.momentSO N k β := by
  obtain ⟨p,B,hp⟩ := momentSO_eventually_polynomial k β
  refine ⟨p.map (algebraMap ℚ ℝ),B,?_⟩
  intro N hN
  have he := Polynomial.eval₂_at_apply (p := p) (algebraMap ℚ ℝ) (N : ℚ)
  rw [← Polynomial.eval_map,map_natCast] at he
  exact he.trans (hp N hN).symm

theorem momentSO_existsUnique_polynomial_tail (k β : ℕ) :
    ∃! p : ℚ[X], ∀ᶠ N : ℕ in atTop,
      Analytic.momentSO N k β=((p.eval (N : ℚ) : ℚ) : ℝ) := by
  obtain ⟨p,B,hp⟩ := momentSO_eventually_polynomial k β
  refine ⟨p,eventually_atTop.mpr ⟨B,hp⟩,?_⟩
  intro q hq
  obtain ⟨C,hC⟩ := eventually_atTop.mp hq
  apply eq_of_eval_eq_progression_tail q p 1 0 (max B C) (by decide)
  intro N hN
  have he := (hC N (by omega)).symm.trans (hp N (by omega))
  simpa only [one_mul,zero_add] using (Rat.cast_injective he)

theorem momentSO_polynomial_tail_degree_leadingCoeff {k β : ℕ}
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ p : ℝ[X], ∃ B : ℕ,
      (∀ N : ℕ, B≤N → p.eval (N : ℝ)=Analytic.momentSO N k β) ∧
      p.natDegree=(k*β)*(2*(k*β)-1)-k ∧
      p.leadingCoeff=Orthogonal.leadingVolume hk hβ hq := by
  obtain ⟨p,B,hp⟩ := momentSO_eventually_real_polynomial k β
  have hlimit : Tendsto
      (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^((k*β)*(2*(k*β)-1)-k))
      atTop (𝓝 (Orthogonal.leadingVolume hk hβ hq)) := by
    apply (Orthogonal.momentSO_normalized_tendsto hk hβ hq).congr'
    filter_upwards [eventually_ge_atTop B] with N hN
    rw [hp N hN]
  obtain ⟨hd,hc⟩ := polynomial_degree_leadingCoeff_of_normalized_limit p
    ((k*β)*(2*(k*β)-1)-k) (Orthogonal.leadingVolume hk hβ hq)
    (ne_of_gt (Orthogonal.leadingVolume_pos hk hβ hq)) hlimit
  exact ⟨p,B,hp,hd,hc⟩

/-- The all-natural-rank version is false even in the first exceptional case. -/
theorem momentSO_one_one_not_all_rank_polynomial :
    ¬∃ p : ℝ[X],∀ N : ℕ,p.eval (N : ℝ)=Analytic.momentSO N 1 1 := by
  rintro ⟨p,hp⟩
  let q : ℝ[X] := C 2*(X+1)
  have he : p=q := by
    apply eq_of_eval_eq_progression_tail p q 1 0 1 (by decide)
    intro N hN
    simp only [one_mul,zero_add]
    rw [hp,Analytic.momentSO_one_one N (by omega)]
    simp only [q,eval_mul,eval_C,eval_add,eval_X,eval_one]
  have hzero := hp 0
  rw [he,Analytic.momentSO_zero_rank] at hzero
  norm_num [q] at hzero

end BaileyKeating.Polynomiality
