import BaileyKeating.OrthogonalJointHaar
import BaileyKeating.OrthogonalPatternFourier
import BaileyKeating.RepeatedPhaseParameters

/-! # The repeated-phase specialization on both orthogonal sides

The signed GT monomials specialize to the exact Fourier frequencies, and the
actual determinant products specialize to the joint SO Haar generating
function. No equality between their Haar and character averages is presumed.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset BaileyKeating.Analytic

theorem patternPhase_eq_weightProduct {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N)
    (θ : Fin k → Angle) :
    patternPhase p θ = ∏ i : Fin k,
      (∏ t ∈ range β, fourier (-weight p.val (2*i.val*β+t+1)) (θ i)) *
      (∏ t ∈ range β, fourier (weight p.val ((2*i.val+1)*β+t+1)) (θ i)) := by
  apply prod_congr rfl
  intro i _
  rw [← fourier_sum, ← fourier_sum, ← fourier_add]
  unfold frequency block
  rw [sum_neg_distrib]
  exact congrArg (fun n : ℤ => fourier n (θ i)) (by ring)

theorem repeatedPhase_monomial {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N)
    (θ : Fin k → Angle) :
    (∏ j, (repeatedPhaseParameters β θ j : ℂ)^weight p.val (j.val+1)) = patternPhase p θ := by
  rw [prod_phaseBlock, patternPhase_eq_weightProduct]
  apply prod_congr rfl
  intro i _
  have h0 (t : Fin β) :
      (repeatedPhaseParameters β θ (phaseBlockEquiv k β ((i,0),t)) : ℂ)^
        weight p.val ((phaseBlockEquiv k β ((i,0),t)).val+1) =
      fourier (-weight p.val (2*i.val*β+t.val+1)) (θ i) := by
    simp only [repeatedPhaseParameters_apply, ite_true, coe_phaseUnits, phase_neg_zpow,
      phaseBlockEquiv_val, Fin.val_zero, add_zero]
  have h1 (t : Fin β) :
      (repeatedPhaseParameters β θ (phaseBlockEquiv k β ((i,1),t)) : ℂ)^
        weight p.val ((phaseBlockEquiv k β ((i,1),t)).val+1) =
      fourier (weight p.val ((2*i.val+1)*β+t.val+1)) (θ i) := by
    simp [phase_zpow]
  rw [Fin.prod_univ_two]
  simp_rw [h0, h1]
  congr 1
  · exact Fin.prod_univ_eq_prod_range
      (fun t => fourier (-weight p.val (2*i.val*β+t+1)) (θ i)) β
  · exact Fin.prod_univ_eq_prod_range
      (fun t => fourier (weight p.val ((2*i.val+1)*β+t+1)) (θ i)) β

theorem rectangularOrthogonalSchur_repeatedPhases (N k β : ℕ) (θ : Fin k → Angle) :
    rectangularOrthogonalSchur N (2*(k*β)) (repeatedPhaseParameters β θ) =
      patternGenerating N k β θ := by
  unfold rectangularOrthogonalSchur patternGenerating
  apply sum_congr rfl
  intro p _
  exact repeatedPhase_monomial p θ

end BaileyKeating.Orthogonal

namespace BaileyKeating.Analytic
open Finset MeasureTheory

theorem characteristicSO_eq_phase_neg {N : ℕ} (g : SO N) (θ : Angle) :
    characteristicSO g θ = charDetSO g (phase (-θ)) := by
  rw [phase_neg]
  rfl

theorem prod_charDetSO_repeatedPhaseParameters {N k : ℕ} (β : ℕ) (θ : Fin k → Angle)
    (g : SO N) :
    (∏ j, charDetSO g (repeatedPhaseParameters β θ j : ℂ)) = jointCharacteristicProductSO β g θ := by
  rw [prod_phaseBlock]
  simp only [repeatedPhaseParameters_apply]
  unfold jointCharacteristicProductSO
  apply prod_congr rfl
  intro i _
  have hneg : charDetSO g (phase (-(θ i))) = characteristicSO g (θ i) :=
    (characteristicSO_eq_phase_neg g (θ i)).symm
  have hpos : charDetSO g (phase (θ i)) = characteristicSO g (-(θ i)) := by
    rw [characteristicSO_eq_phase_neg, neg_neg]
  simp [Fin.prod_univ_two, hneg, hpos]

theorem jointHaarGeneratingSO_eq_repeatedAverage (N k β : ℕ) (θ : Fin k → Angle) :
    jointHaarGeneratingSO N k β θ = averageCharacteristicProductSO N (2*(k*β))
      (fun j => (repeatedPhaseParameters β θ j : ℂ)) := by
  unfold jointHaarGeneratingSO averageCharacteristicProductSO
  simp only [prod_charDetSO_repeatedPhaseParameters]

end BaileyKeating.Analytic
