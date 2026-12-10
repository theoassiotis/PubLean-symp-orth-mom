import BaileyKeating.RankTwoFourierMultiplicity
import Mathlib.Order.Interval.Set.Infinite

/-! # The coefficientwise polynomiality shortcut fails away from the constant term -/

noncomputable section
namespace BaileyKeating
open Polynomial

theorem rankTwoFourierMultiplicity_three_large (N : ℕ) (hN : 3≤N) :
    rankTwoFourierMultiplicity N 3 = ((N : ℝ)-2)*((N : ℝ)-1)/2 := by
  rw [rankTwoFourierMultiplicity_eq, if_pos hN]
  rw [Nat.cast_sub hN]
  push_cast
  ring

/-- The fixed frequency `-6` coefficient is not polynomial in all natural ranks.
This does not contradict polynomiality of the frequency-zero moment. -/
theorem not_polynomial_rankTwoFourierMultiplicity :
    ¬ ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ) = rankTwoFourierMultiplicity N 3 := by
  rintro ⟨p, hp⟩
  let q : ℝ[X] := (X-2)*(X-1)*C (1/2)
  have heq : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : ((fun n : ℕ => (n : ℝ)) '' Set.Ici 3).Infinite :=
      (Set.Ici_infinite (3 : ℕ)).image Nat.cast_injective.injOn
    apply hinf.mono
    rintro _ ⟨N, hN, rfl⟩
    change p.eval (N : ℝ)=q.eval (N : ℝ)
    rw [hp N, rankTwoFourierMultiplicity_three_large N hN]
    simp only [q, eval_mul, eval_sub, eval_X, eval_ofNat, eval_one, eval_C]
    ring
  have h := hp 0
  rw [heq] at h
  norm_num [q, rankTwoFourierMultiplicity_eq] at h

theorem rankTwoFourierMultiplicity_four_large (N : ℕ) (hN : 4≤N) :
    rankTwoFourierMultiplicity N 4 = ((N : ℝ)-3)*((N : ℝ)-2)/2 := by
  rw [rankTwoFourierMultiplicity_eq, if_pos hN, Nat.cast_sub hN]
  push_cast
  ring

/-- The obstruction persists if rank zero is excluded, as in the source. -/
theorem not_polynomial_rankTwoFourierMultiplicity_positive :
    ¬ ∃ p : ℝ[X], ∀ N : ℕ, 0<N → p.eval (N : ℝ) = rankTwoFourierMultiplicity N 4 := by
  rintro ⟨p, hp⟩
  let q : ℝ[X] := (X-3)*(X-2)*C (1/2)
  have heq : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : ((fun n : ℕ => (n : ℝ)) '' Set.Ici 4).Infinite :=
      (Set.Ici_infinite (4 : ℕ)).image Nat.cast_injective.injOn
    apply hinf.mono
    rintro _ ⟨N, hN, rfl⟩
    change p.eval (N : ℝ)=q.eval (N : ℝ)
    rw [hp N (by have : 4≤N := hN; omega), rankTwoFourierMultiplicity_four_large N hN]
    simp only [q, eval_mul, eval_sub, eval_X, eval_ofNat, eval_C]
    ring
  have h := hp 1 (by decide)
  rw [heq] at h
  norm_num [q, rankTwoFourierMultiplicity_eq] at h

namespace Analytic
open MeasureTheory Finset

/-- A twisted Fourier coefficient of the actual averaged characteristic product. -/
theorem integral_jointHaarGenerating_one_twisted (N l : ℕ) :
    (∫ θ : Fin 1 → Angle, jointHaarGenerating N 1 1 θ * fourier (2*(l : ℤ)) (θ 0)
      ∂torusHaar 1) = (rankTwoFourierMultiplicity N l : ℂ) := by
  classical
  have hi (p : RectSp N 1 1) :
      (∫ θ : Fin 1 → Angle, patternPhase p θ * fourier (2*(l : ℤ)) (θ 0)
        ∂torusHaar 1) = if frequency p 0 = -2*(l : ℤ) then 1 else 0 := by
    have he : (fun θ : Fin 1 → Angle => patternPhase p θ * fourier (2*(l : ℤ)) (θ 0)) =
        fun θ => ∏ i : Fin 1, fourier (frequency p 0+2*(l : ℤ)) (θ i) := by
      funext θ
      rw [Fin.prod_univ_one, fourier_add]
      simp only [patternPhase, Fin.prod_univ_one]
    rw [he]
    change (∫ θ : Fin 1 → Angle, ∏ i : Fin 1, fourier (frequency p 0+2*(l : ℤ)) (θ i)
      ∂Measure.pi (fun _ => angleHaar)) = _
    rw [integral_fintype_prod_eq_prod, Fin.prod_univ_one, integral_fourier]
    simp only [show frequency p 0+2*(l : ℤ)=0 ↔ frequency p 0 = -2*(l : ℤ) by omega]
  simp_rw [jointHaarGenerating_eq_patternGenerating]
  unfold patternGenerating
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum]
  · simp_rw [hi]
    rw [rankTwoFourierMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]
    push_cast
    exact sum_boole _ _
  · intro p _
    exact ((continuous_patternPhase p).mul
      ((fourier (2*(l : ℤ))).continuous.comp (continuous_apply 0))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Regularity of the averaged product does not make every fixed Fourier
coefficient polynomial in all ranks. The constant-term theorem needs its own proof. -/
theorem not_polynomial_twisted_jointHaarGenerating :
    ¬ ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ) =
      (∫ θ : Fin 1 → Angle, jointHaarGenerating N 1 1 θ * fourier 6 (θ 0)
        ∂torusHaar 1).re := by
  rintro ⟨p, hp⟩
  apply not_polynomial_rankTwoFourierMultiplicity
  refine ⟨p, fun N => ?_⟩
  have he := integral_jointHaarGenerating_one_twisted N 3
  norm_num only at he
  have hn := hp N
  rw [he, Complex.ofReal_re] at hn
  exact hn

theorem not_polynomial_twisted_jointHaarGenerating_positive :
    ¬ ∃ p : ℝ[X], ∀ N : ℕ, 0<N → p.eval (N : ℝ) =
      (∫ θ : Fin 1 → Angle, jointHaarGenerating N 1 1 θ * fourier 8 (θ 0)
        ∂torusHaar 1).re := by
  rintro ⟨p, hp⟩
  apply not_polynomial_rankTwoFourierMultiplicity_positive
  refine ⟨p, fun N hN => ?_⟩
  have he := integral_jointHaarGenerating_one_twisted N 4
  norm_num only at he
  have hn := hp N hN
  rw [he, Complex.ofReal_re] at hn
  exact hn

end Analytic
end BaileyKeating
