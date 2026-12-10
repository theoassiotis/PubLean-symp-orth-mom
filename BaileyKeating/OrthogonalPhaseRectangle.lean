import BaileyKeating.OrthogonalRectangleCollision
import BaileyKeating.PhaseRectangleExpansion

/-! # Polynomial-weighted even rays for the actual orthogonal rectangle

The fixed type-C root factors used to clear the orthogonal identity are
units after collision extraction. The cosine numerator adds rather than
subtracts the two powers; all finite-jet and even-ray arguments still apply.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Polynomiality
open Polynomial Finset Collision

theorem orthogonal_phaseNumerator_finiteEvenRayJets {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    finiteEvenRayJets k (fun N => Orthogonal.multiplicativeNumerator N
      (fun j => signedPhaseUnit k (block j) (sign j))) := by
  unfold Orthogonal.multiplicativeNumerator Orthogonal.clearedRectangleNumerator
  apply finiteEvenRayJets_mul (finiteEvenRayJets_const k _)
  apply finiteEvenRayJets_det
  intro i j
  simp only [Matrix.of_apply]
  obtain ⟨w,hw⟩ := signedPhaseUnit_encoding k (block i) (sign i)
  have h₁ : ∀ N,2*N+2*m-j.val=2*N+(2*m-j.val) := by
    intro N
    have := j.isLt
    omega
  simp_rw [h₁]
  apply finiteEvenRayJets_add
  · exact finiteEvenRayJets_affinePower k _ _ w hw 2 (2*m-j.val) (by decide)
  · simpa only [zero_mul,zero_add] using
      finiteEvenRayJets_affinePower k _ _ w hw 0 j.val (by decide)

def orthogonalPhaseRectangleSequence {k m : ℕ} (block : Fin m → Fin k) (sign : Fin m → Bool)
    (N : ℕ) : OrderedLaurent k :=
  orderedPhaseEmbedding k (Orthogonal.rectangleUnitSum (N+1)
    (fun j => signedPhaseUnit k (block j) (sign j)))

theorem orthogonalPhaseRectangleSequence_mem_evenRaySpan {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    orthogonalPhaseRectangleSequence block sign ∈ evenRaySpan k := by
  letI : CharZero (LaurentSeries (PhaseField k)) := algebraRat.charZero _
  let a := fun j => signedPhaseUnit k (block j) (sign j)
  let r := multiplicativeCollisionOrder a
  have hu := phaseNodes_collision_leading_unit block sign
  let u : (PhaseCoefficientRing k)ˣ := hu.unit
  have huval : (u : PhaseCoefficientRing k)=(multiplicativeDenominator a).coeff r := hu.unit_spec
  have hsolve (N : ℕ) : Orthogonal.rectangleUnitSum (N+1) a=
      (u⁻¹ : (PhaseCoefficientRing k)ˣ)*(Orthogonal.multiplicativeNumerator N a).coeff r := by
    rw [Orthogonal.multiplicative_collision_coefficient (phaseFormalEmbedding k)
      (phaseFormalEmbedding_injective k),← huval]
    simp
  have h := evenRaySpan_mul (evenRaySpan_const k (u⁻¹ : (PhaseCoefficientRing k)ˣ))
    (orthogonal_phaseNumerator_finiteEvenRayJets block sign r)
  convert h using 1
  funext N
  exact (congrArg (orderedPhaseEmbedding k) (hsolve N)).trans
    ((orderedPhaseEmbedding k).map_mul _ _)

theorem orthogonalPhaseRectangle_constantTerm_eventually_polynomial {k m : ℕ}
    (block : Fin m → Fin k) (sign : Fin m → Bool) :
    ∃ p : ℚ[X], ∃ B : ℕ, ∀ N : ℕ, B≤N →
      orderedConstantTerm k (orthogonalPhaseRectangleSequence block sign N)=p.eval (N : ℚ) := by
  obtain ⟨p,hp⟩ := evenRaySpan_constantTerm (orthogonalPhaseRectangleSequence_mem_evenRaySpan block sign)
  exact ⟨p,Filter.eventually_atTop.1 hp⟩

end BaileyKeating.Polynomiality
