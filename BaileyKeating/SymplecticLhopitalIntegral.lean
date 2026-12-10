import BaileyKeating.SpectralCollision
import BaileyKeating.SymplecticHaarCount

/-! # The L'Hôpital formula for the actual symplectic Haar moment

This specializes the finite collision calculation to the paper's literal
inverse-pair phase blocks.  It includes angular collision and endpoint values.
-/

noncomputable section
namespace BaileyKeating.Analytic
open TypeC MeasureTheory

theorem repeatedPhase_spectralCoordinate_apply {k : ℕ} (β : ℕ)
    (θ : Fin k → Angle) (i : Fin k) (s : Fin 2) (t : Fin β) :
    spectralCoordinate (repeatedPhaseParameters β θ) (phaseBlockEquiv k β ((i,s),t)) =
      phase (θ i) + phase (-(θ i)) := by
  simp only [spectralCoordinate, repeatedPhaseParameters_apply]
  by_cases hs : s = 0
  · simp only [hs, if_true, coe_phaseUnits]
    rw [inv_eq_of_mul_eq_one_right (phase_neg_mul (θ i)), add_comm]
  · simp only [hs, if_false, coe_phaseUnits]
    rw [inv_eq_of_mul_eq_one_right (phase_mul_neg (θ i))]

/-- Derivative quotient after cancellation of all repeated inverse-pair poles. -/
def lhopitalJointIntegrand (N k β : ℕ) (θ : Fin k → Angle) : ℂ :=
  spectralLhopitalQuotient (rectangleSignature (2*(k*β)) N)
    (spectralCoordinate (repeatedPhaseParameters β θ))

theorem lhopitalJointIntegrand_eq_jointHaarGenerating (N k β : ℕ) (θ : Fin k → Angle) :
    lhopitalJointIntegrand N k β θ = jointHaarGenerating N k β θ := by
  rw [lhopitalJointIntegrand, spectralLhopitalQuotient_eq_character,
    gtSymplecticSchur_rectangle, rectangularSymplecticSchur_repeatedPhases,
    jointHaarGenerating_eq_patternGenerating]

theorem lhopitalJointIntegrand_denominator_ne_zero (k β : ℕ) (θ : Fin k → Angle) :
    iteratedDeriv (collisionOrder (spectralCoordinate (repeatedPhaseParameters β θ)))
      (fun t : ℂ => (collisionDenominator
        (spectralCoordinate (repeatedPhaseParameters β θ))).eval t) 0 ≠ 0 :=
  collision_denominator_derivative_ne_zero _

theorem continuous_lhopitalJointIntegrand (N k β : ℕ) :
    Continuous (lhopitalJointIntegrand N k β) := by
  change Continuous (fun θ => lhopitalJointIntegrand N k β θ)
  simp_rw [lhopitalJointIntegrand_eq_jointHaarGenerating]
  exact continuous_jointHaarGenerating N k β

theorem integrable_lhopitalJointIntegrand (N k β : ℕ) :
    Integrable (lhopitalJointIntegrand N k β) (torusHaar k) :=
  (continuous_lhopitalJointIntegrand N k β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The source's original Haar moment equals the integral of the checked derivative formula. -/
theorem momentSp_eq_lhopital_integral (N k β : ℕ) :
    (momentSp N k β : ℂ) = ∫ θ, lhopitalJointIntegrand N k β θ ∂torusHaar k := by
  simp_rw [lhopitalJointIntegrand_eq_jointHaarGenerating]
  exact momentSp_eq_jointHaar N k β

end BaileyKeating.Analytic
