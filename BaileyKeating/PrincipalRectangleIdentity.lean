import BaileyKeating.PrincipalDenominatorJets

/-! # Principal specialization of the rectangular Weyl identity -/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Matrix Finset TypeC

def principalNodes {A : Type*} [CommRing A] {m : ℕ} (u : Aˣ) (d : Fin m → ℕ) : Fin m → Aˣ :=
  fun i => u^d i

theorem principal_rectangle_alternant {K : Type*} [Field K] (N m : ℕ) (u : Kˣ) :
    characterAlternant (rectangleSignature m N) (principalNodes u (descendingRate m))=
      (weylDenominator (principalNodes u (fun i => N+descendingRate m i))).transpose := by
  ext i j
  have hd : N+m-i.val=N+descendingRate m i := by unfold descendingRate; have := i.isLt; omega
  simp only [characterAlternant,rectangleSignature,principalNodes,Matrix.of_apply,
    Matrix.transpose_apply,weylDenominator,hd,Units.val_pow_eq_pow_val,inv_pow,← pow_mul]
  simp only [descendingRate]
  congr 1 <;> rw [mul_comm]

theorem clearedDenominator_units {K : Type*} [Field K] {m : ℕ} (x : Fin m → Kˣ) :
    clearedWeylDenominator (fun i => (x i : K))=(∏ i,(x i : K))^m*(weylDenominator x).det := by
  have hx : (∏ i,(x i : K))≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero (x i))
  rw [weylDenominator_det]
  exact (mul_div_cancel₀ _ (pow_ne_zero m hx)).symm

theorem principal_rectangle_identity {K : Type*} [Field K] (N m : ℕ) (u : Kˣ) :
    (∏ i,(principalNodes u (fun i => N+descendingRate m i) i : K))^m*
      clearedWeylDenominator (fun i => (principalNodes u (descendingRate m) i : K))*
      rectangleUnitSum N (principalNodes u (descendingRate m))=
    (∏ i,(principalNodes u (descendingRate m) i : K))^(N+m)*
      clearedWeylDenominator (fun i => (principalNodes u (fun i => N+descendingRate m i) i : K)) := by
  have h := gtSymplecticSchur_alternant (rectangleSignature m N) (principalNodes u (descendingRate m))
  rw [principal_rectangle_alternant,Matrix.det_transpose] at h
  rw [rectangleUnitSum_field,clearedDenominator_units,clearedDenominator_units,pow_add]
  rw [← h]
  ring

theorem principal_rectangle_identity_of_injective {A K : Type*} [CommRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) (N m : ℕ) (u : Aˣ) :
    (∏ i,(principalNodes u (fun i => N+descendingRate m i) i : A))^m*
      clearedWeylDenominator (fun i => (principalNodes u (descendingRate m) i : A))*
      rectangleUnitSum N (principalNodes u (descendingRate m))=
    (∏ i,(principalNodes u (descendingRate m) i : A))^(N+m)*
      clearedWeylDenominator (fun i => (principalNodes u (fun i => N+descendingRate m i) i : A)) := by
  apply hf
  simp only [map_mul,map_pow,map_prod,rectangleUnitSum_map]
  have h := principal_rectangle_identity N m (Units.map f.toMonoidHom u)
  simpa only [principalNodes,clearedWeylDenominator,map_mul,map_sub,map_pow,map_one,map_prod,
    Units.coe_map,Units.val_pow_eq_pow_val] using h

end BaileyKeating.SymmetryPoint
