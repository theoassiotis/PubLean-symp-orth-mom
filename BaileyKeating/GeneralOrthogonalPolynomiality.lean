import BaileyKeating.OrthogonalPositiveEhrhart
import BaileyKeating.OrthogonalPolynomialTail

/-! # General orthogonal moment polynomiality on every positive natural rank

The rational signed-region Ehrhart constituents and the actual Haar
polynomial tail now collapse. Rank zero remains outside the statement,
as required by the formally proved exceptional-case obstruction.
-/
noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Filter
open scoped Topology

theorem orthogonal_gtCount_polynomial_pos (k β : ℕ) :
    ∃ p : ℚ[X],∀ N : ℕ,0<N → (Nat.card (Orthogonal.GT N k β) : ℚ)=p.eval (N : ℚ) := by
  obtain ⟨p,B,hp⟩ := momentSO_eventually_polynomial k β
  refine ⟨p,positive_quasipolynomial_eq_of_eventual (Orthogonal.gtCount_quasipolynomial_pos k β) p B ?_⟩
  intro N hN
  have he := hp N hN
  rw [Analytic.momentSO_eq_gt_count] at he
  exact_mod_cast he

theorem momentSO_polynomial_pos (k β : ℕ) :
    ∃ p : ℚ[X],∀ N : ℕ,0<N → Analytic.momentSO N k β=((p.eval (N : ℚ) : ℚ) : ℝ) := by
  obtain ⟨p,hp⟩ := orthogonal_gtCount_polynomial_pos k β
  refine ⟨p,?_⟩
  intro N hN
  rw [Analytic.momentSO_eq_gt_count]
  exact_mod_cast hp N hN

theorem momentSO_real_polynomial_pos (k β : ℕ) :
    ∃ p : ℝ[X],∀ N : ℕ,0<N → p.eval (N : ℝ)=Analytic.momentSO N k β := by
  obtain ⟨p,hp⟩ := momentSO_polynomial_pos k β
  refine ⟨p.map (algebraMap ℚ ℝ),?_⟩
  intro N hN
  have he := Polynomial.eval₂_at_apply (p := p) (algebraMap ℚ ℝ) (N : ℚ)
  rw [← Polynomial.eval_map,map_natCast] at he
  exact he.trans (hp N hN).symm

theorem momentSO_polynomial_degree_leadingCoeff {k β : ℕ}
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ,0<N → p.eval (N : ℝ)=Analytic.momentSO N k β) ∧
      p.natDegree=(k*β)*(2*(k*β)-1)-k ∧
      p.leadingCoeff=Orthogonal.leadingVolume hk hβ hq := by
  obtain ⟨p,hp⟩ := momentSO_real_polynomial_pos k β
  have hlimit : Tendsto
      (fun N : ℕ => p.eval (N : ℝ)/(N : ℝ)^((k*β)*(2*(k*β)-1)-k))
      atTop (𝓝 (Orthogonal.leadingVolume hk hβ hq)) := by
    apply (Orthogonal.momentSO_normalized_tendsto hk hβ hq).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hp N (by omega)]
  obtain ⟨hd,hc⟩ := polynomial_degree_leadingCoeff_of_normalized_limit p
    ((k*β)*(2*(k*β)-1)-k) (Orthogonal.leadingVolume hk hβ hq)
    (ne_of_gt (Orthogonal.leadingVolume_pos hk hβ hq)) hlimit
  exact ⟨p,hp,hd,hc⟩

end BaileyKeating.Polynomiality
