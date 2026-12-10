import BaileyKeating.GeneralOrthogonalPolynomiality

/-! # The orthogonal main theorem with the corrected volume charts

The actual Haar moment and signed GT count are unchanged. The coefficient
uses the corrected integral charts, since the printed fixed projection was
formally disproved. The exceptional pair has its separate explicit formula.
-/
noncomputable section
namespace BaileyKeating
open Polynomial Filter Asymptotics

theorem orthogonal_corrected_main_theorem {k β : ℕ}
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ p : ℝ[X],
      (∀ N : ℕ,0<N → p.eval (N : ℝ)=Analytic.momentSO N k β) ∧
      (∀ N : ℕ,0<N → p.eval (N : ℝ)=(Nat.card (Orthogonal.GT N k β) : ℝ)) ∧
      p.natDegree=(k*β)*(2*(k*β)-1)-k ∧
      p.leadingCoeff=Orthogonal.leadingVolume hk hβ hq ∧
      0<Orthogonal.leadingVolume hk hβ hq ∧
      (fun N : ℕ => Analytic.momentSO N k β-
        Orthogonal.leadingVolume hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)) =O[atTop]
        (fun N : ℕ => (N : ℝ)^((k*β)*(2*(k*β)-1)-k-1)) := by
  obtain ⟨p,hp,hd,hc⟩ := Polynomiality.momentSO_polynomial_degree_leadingCoeff hk hβ hq
  exact ⟨p,hp,(fun N hN => (hp N hN).trans (Analytic.momentSO_eq_gt_count N k β)),
    hd,hc,Orthogonal.leadingVolume_pos hk hβ hq,Orthogonal.momentSO_volume_isBigO hk hβ hq⟩

end BaileyKeating
