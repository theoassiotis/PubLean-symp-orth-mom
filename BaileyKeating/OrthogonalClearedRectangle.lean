import BaileyKeating.OrthogonalWeylGT
import BaileyKeating.FormalRectangleCollision

/-! # A division-free orthogonal rectangle identity at positive rank

We index the rank by N+1. Clearing with the already used type-C denominator
adds the fixed square-root factors to the cosine numerator. All moving
powers then have slopes zero or two, including at singular parameter tuples.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Matrix Finset TypeC

def rectangleUnitSum {A : Type*} [CommRing A] {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) : A :=
  (∏ i, (x i : A))^N * ∑ p : RectangularPatterns m N,
    ∏ i, (((x i)^weight p.val (i.val+1) : Aˣ) : A)

theorem rectangleUnitSum_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) :
    f (rectangleUnitSum N x)=rectangleUnitSum N (fun i => Units.map f (x i)) := by
  have hz (u : Aˣ) (w : ℤ) :
      f ((u^w : Aˣ) : A)=(((Units.map f u)^w : Bˣ) : B) := by
    rw [← map_zpow]
    rfl
  simp only [rectangleUnitSum,map_mul,map_pow,map_prod,map_sum,hz,Units.coe_map]
  rfl

theorem rectangleUnitSum_field {K : Type*} [Field K] {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    rectangleUnitSum N x=(∏ i,(x i : K))^N*gtOrthogonalSchur (rectangleSignature m N) x := by
  unfold rectangleUnitSum gtOrthogonalSchur
  congr 1
  symm
  apply Fintype.sum_equiv (rectangularTopEquiv m N)
  intro p
  simp only [patternMonomial,Units.val_zpow_eq_zpow_val]
  rfl

/-- The parameter N denotes actual rank N+1. -/
def clearedRectangleNumerator {A : Type*} [CommRing A] {m : ℕ} (N : ℕ) (x : Fin m → A) : A :=
  (∏ i,(x i^2-1)) * (Matrix.of (fun i j : Fin m => x i^(2*N+2*m-j.val)+x i^j.val)).det

theorem clearedCosineNumerator_eq {K : Type*} [Field K] {m : ℕ} (N : ℕ) (x : Fin m → Kˣ) :
    (Matrix.of (fun i j : Fin m => (x i : K)^(2*N+2*m-j.val)+(x i : K)^j.val)).det=
      (∏ i,(x i : K))^(N+m)*(TypeD.characterAlternant (rectangleSignature m (N+1)) x).det := by
  have hm : Matrix.of (fun i j : Fin m => (x i : K)^(2*N+2*m-j.val)+(x i : K)^j.val)=
      Matrix.of (fun i j : Fin m =>
        (x i : K)^(N+m)*(TypeD.characterAlternant (rectangleSignature m (N+1)) x).transpose i j) := by
    ext i j
    have hj := j.isLt
    have hd : N+1+m-1-j.val=N+m-j.val := by omega
    have hp : N+m-j.val≠0 := by omega
    simp only [Matrix.of_apply,Matrix.transpose_apply,TypeD.characterAlternant,
      TypeD.characterDegree,rectangleSignature,hd,TypeD.normalizedLaurentPower,if_neg hp]
    have h₁ : 2*N+2*m-j.val=(N+m)+(N+m-j.val) := by omega
    have h₂ : N+m=j.val+(N+m-j.val) := by omega
    rw [h₁,pow_add,mul_add]
    congr 1
    conv_rhs => lhs; rw [h₂,pow_add]
    rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero (x i))),mul_one]
  rw [hm,Matrix.det_mul_column,Finset.prod_pow,Matrix.det_transpose]

theorem clearedRectangleIdentity {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (N : ℕ) (x : Fin m → Kˣ) :
    TypeC.clearedWeylDenominator (fun i => (x i : K))*rectangleUnitSum (N+1) x=
      clearedRectangleNumerator N (fun i => (x i : K)) := by
  let P := ∏ i,(x i : K)
  let Q := ∏ i,((x i : K)^2-1)
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i))
  have hclear : TypeC.clearedWeylDenominator (fun i => (x i : K))=
      P^m*(TypeC.weylDenominator x).det := by
    rw [TypeC.weylDenominator_det]
    exact (mul_div_cancel₀ _ (pow_ne_zero m hP)).symm
  have hroot : (∏ i,((x i : K)-(x i : K)⁻¹))*P=Q := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp
    field_simp
  have hden : TypeC.clearedWeylDenominator (fun i => (x i : K))*P=
      Q*P^m*(TypeD.normalizedDenominator x).det := by
    rw [hclear,TypeC.weylDenominator_det_spectral,← TypeD.normalizedDenominator_det]
    calc
      _ = ((∏ i,((x i : K)-(x i : K)⁻¹))*P)*P^m*(TypeD.normalizedDenominator x).det := by ring
      _ = _ := by rw [hroot]
  rw [rectangleUnitSum_field,clearedRectangleNumerator,clearedCosineNumerator_eq]
  change _=Q*(P^(N+m)*(TypeD.characterAlternant (rectangleSignature m (N+1)) x).det)
  calc
    _ = (TypeC.clearedWeylDenominator (fun i => (x i : K))*P)*P^N*
        gtOrthogonalSchur (rectangleSignature m (N+1)) x := by rw [pow_succ]; ring
    _ = Q*P^(N+m)*((TypeD.normalizedDenominator x).det*
        gtOrthogonalSchur (rectangleSignature m (N+1)) x) := by rw [hden,pow_add]; ring
    _ = _ := by rw [gtOrthogonalSchur_alternant]; ring

theorem clearedRectangleIdentity_of_injective {A K : Type*} [CommRing A] [Field K] [CharZero K]
    (f : A →+* K) (hf : Function.Injective f) {m : ℕ} (N : ℕ) (x : Fin m → Aˣ) :
    TypeC.clearedWeylDenominator (fun i => (x i : A))*rectangleUnitSum (N+1) x=
      clearedRectangleNumerator N (fun i => (x i : A)) := by
  apply hf
  rw [map_mul,rectangleUnitSum_map]
  have h := clearedRectangleIdentity N (fun i => Units.map f.toMonoidHom (x i))
  simpa only [TypeC.clearedWeylDenominator,clearedRectangleNumerator,map_mul,map_prod,map_pow,
    map_sub,map_add,map_one,RingHom.map_det,Units.coe_map,RingHom.mapMatrix_apply,Matrix.map,
    Matrix.of_apply,MonoidHom.coe_coe] using h

end BaileyKeating.Orthogonal
