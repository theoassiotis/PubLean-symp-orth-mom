import BaileyKeating.PrincipalRectangleIdentity

/-! # The rectangular GT count from an exact principal-specialization limit -/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset TypeC

def principalUnit : (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (PowerSeries.constantCoeff
    (1+PowerSeries.X : PowerSeries ℚ)) by simp)).unit

@[simp] theorem principalUnit_val : (principalUnit : PowerSeries ℚ)=1+PowerSeries.X :=
  IsUnit.unit_spec _

@[simp] theorem principalUnit_constantCoeff :
    PowerSeries.constantCoeff (principalUnit : PowerSeries ℚ)=1 := by
  rw [principalUnit_val,map_add,map_one,PowerSeries.constantCoeff_X,add_zero]

theorem principalDenominator_coe {m : ℕ} (d : Fin m → ℕ) :
    (principalDenominator d : PowerSeries ℚ)=
      clearedWeylDenominator (fun i => (principalNodes principalUnit d i : PowerSeries ℚ)) := by
  change Polynomial.coeToPowerSeries.ringHom (principalDenominator d)=_
  simp only [principalDenominator,clearedWeylDenominator,map_prod,map_mul,map_sub,map_pow,map_one,
    map_add,principalNodes,Units.val_pow_eq_pow_val,principalUnit_val,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X]

theorem rectangleUnitSum_one (N m : ℕ) :
    rectangleUnitSum N (fun _ : Fin m => (1 : ℚˣ))=
      (Nat.card (TypeC.Pattern (rectangleSignature m N)) : ℚ) := by
  simp only [rectangleUnitSum,Units.val_one,Finset.prod_const_one,one_pow,one_zpow,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul,Nat.card_eq_fintype_card]

theorem rectangleUnitSum_principal_constantCoeff (N m : ℕ) :
    PowerSeries.constantCoeff (rectangleUnitSum N (principalNodes principalUnit (descendingRate m)))=
      (Nat.card (TypeC.Pattern (rectangleSignature m N)) : ℚ) := by
  rw [rectangleUnitSum_map]
  have hnodes : (fun i => Units.map (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ)
      (principalNodes principalUnit (descendingRate m) i))=(fun _ : Fin m => (1 : ℚˣ)) := by
    funext i
    apply Units.ext
    change PowerSeries.constantCoeff ((principalUnit : PowerSeries ℚ)^descendingRate m i)=1
    rw [map_pow,principalUnit_constantCoeff,one_pow]
  rw [hnodes,rectangleUnitSum_one]

theorem rectangular_count_principal_identity (N m : ℕ) :
    principalLeading (descendingRate m)*(Nat.card (TypeC.Pattern (rectangleSignature m N)) : ℚ)=
      principalLeading (fun i => N+descendingRate m i) := by
  let a : Fin m → ℕ := fun i => N+descendingRate m i
  have hρ : ∀ i j : Fin m,i<j → descendingRate m j≤descendingRate m i :=
    fun i j hij => (descendingRate_strict i j hij).le
  have ha : ∀ i j : Fin m,i<j → a j≤a i := fun i j hij => Nat.add_le_add_left (hρ i j hij) N
  have hi := principal_rectangle_identity_of_injective (HahnSeries.ofPowerSeries ℤ ℚ)
    (HahnSeries.ofPowerSeries_injective) N m principalUnit
  rw [← principalDenominator_coe,← principalDenominator_coe,
    principalDenominator_factor _ hρ,principalDenominator_factor _ ha,
    Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
    Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] at hi
  let P := ∏ i,(principalNodes principalUnit (descendingRate m) i : PowerSeries ℚ)
  let A := ∏ i,(principalNodes principalUnit a i : PowerSeries ℚ)
  have hcancel : A^m*(principalResidual (descendingRate m) : PowerSeries ℚ)*
      rectangleUnitSum N (principalNodes principalUnit (descendingRate m))=
      P^(N+m)*(principalResidual a : PowerSeries ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero (principalOrder m) PowerSeries.X_ne_zero)
    convert hi using 1 <;> dsimp only [P,A,a] <;> ring
  have hc := congrArg (PowerSeries.constantCoeff : PowerSeries ℚ → ℚ) hcancel
  have hP : PowerSeries.constantCoeff P=1 := by
    simp only [P,map_prod,principalNodes,Units.val_pow_eq_pow_val,map_pow,
      principalUnit_constantCoeff,one_pow,Finset.prod_const_one]
  have hA : PowerSeries.constantCoeff A=1 := by
    simp only [A,map_prod,principalNodes,Units.val_pow_eq_pow_val,map_pow,
      principalUnit_constantCoeff,one_pow,Finset.prod_const_one]
  simpa only [map_mul,map_pow,hP,hA,one_pow,one_mul,Polynomial.constantCoeff_coe,
    Polynomial.coeff_zero_eq_eval_zero,principalResidual_eval_zero,
    rectangleUnitSum_principal_constantCoeff] using hc

end BaileyKeating.SymmetryPoint
