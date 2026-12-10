import BaileyKeating.OrthogonalClearedRectangle

/-! # Finite collision extraction for the positive-rank orthogonal rectangle -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Polynomial Finset Collision
variable {A : Type*} [CommRing A] [Algebra ℚ A]

def multiplicativeNumerator {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) : A[X] :=
  clearedRectangleNumerator N (multiplicativePath a)

theorem multiplicative_collision_identity {K : Type*} [Field K] [CharZero K]
    (f : PowerSeries A →+* K) (hf : Function.Injective f)
    {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) :
    (multiplicativeDenominator a : PowerSeries A)*
      rectangleUnitSum (N+1) (multiplicativePathUnit a)=(multiplicativeNumerator N a : PowerSeries A) := by
  have h := clearedRectangleIdentity_of_injective f hf N (multiplicativePathUnit a)
  change Polynomial.coeToPowerSeries.ringHom (multiplicativeDenominator a)*
    rectangleUnitSum (N+1) (multiplicativePathUnit a)=
      Polynomial.coeToPowerSeries.ringHom (multiplicativeNumerator N a)
  simpa only [multiplicativeDenominator,multiplicativeNumerator,TypeC.clearedWeylDenominator,
    clearedRectangleNumerator,multiplicativePathUnit,map_mul,map_prod,map_sub,map_add,map_pow,
    map_one,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map,Matrix.of_apply,
    Polynomial.coeToPowerSeries.ringHom_apply] using h

theorem multiplicative_collision_coefficient {K : Type*} [Field K] [CharZero K]
    (f : PowerSeries A →+* K) (hf : Function.Injective f)
    {m : ℕ} (N : ℕ) (a : Fin m → Aˣ) :
    (multiplicativeNumerator N a).coeff (multiplicativeCollisionOrder a)=
      (multiplicativeDenominator a).coeff (multiplicativeCollisionOrder a)*rectangleUnitSum (N+1) a := by
  have h := congrArg (PowerSeries.coeff (multiplicativeCollisionOrder a))
    (multiplicative_collision_identity f hf N a)
  rw [multiplicativeDenominator_factor,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
    mul_assoc] at h
  have hc := rectangleUnitSum_map PowerSeries.constantCoeff (N+1) (multiplicativePathUnit a)
  have hnodes : (fun i => Units.map (PowerSeries.constantCoeff : PowerSeries A →+* A).toMonoidHom
      (multiplicativePathUnit a i))=a := funext (multiplicativePathUnit_constantCoeff a)
  change PowerSeries.constantCoeff (rectangleUnitSum (N+1) (multiplicativePathUnit a))=
    rectangleUnitSum (N+1) (fun i => Units.map (PowerSeries.constantCoeff : PowerSeries A →+* A).toMonoidHom
      (multiplicativePathUnit a i)) at hc
  rw [hnodes] at hc
  rw [PowerSeries.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff,map_mul,Polynomial.constantCoeff_coe,
    coeff_zero_eq_eval_zero,hc,Polynomial.coeff_coe] at h
  rw [multiplicativeDenominator_coeff_order]
  exact h.symm

end BaileyKeating.Orthogonal
