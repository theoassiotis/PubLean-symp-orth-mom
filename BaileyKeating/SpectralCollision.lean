import BaileyKeating.SpectralVandermonde
import BaileyKeating.PolynomialCollision

/-! # Resolving every collision of the symplectic spectral alternants

The path separates coordinates by distinct integral slopes.  Its exact
vanishing order counts equal spectral pairs, independently of the rank N.
-/

noncomputable section
namespace BaileyKeating.TypeC
open Finset Polynomial

def collisionPath {m : ℕ} (y : Fin m → ℂ) (j : Fin m) : ℂ[X] :=
  Polynomial.C (y j) + Polynomial.C (j.val : ℂ) * Polynomial.X

def collisionOrder {m : ℕ} (y : Fin m → ℂ) : ℕ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, if y i = y j then 1 else 0

def collisionResidual {m : ℕ} (y : Fin m → ℂ) : ℂ[X] :=
  ∏ i, ∏ j ∈ Finset.Ioi i,
    if y i = y j then Polynomial.C ((i.val : ℂ) - (j.val : ℂ))
    else collisionPath y i - collisionPath y j

def collisionDenominator {m : ℕ} (y : Fin m → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (collisionPath y) (spectralWeylAlternant m).det

def collisionNumerator {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (collisionPath y) (gtSpectralAlternant lam).det

theorem collisionNumerator_explicit {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) :
    collisionNumerator lam y = (Matrix.of (fun i j : Fin m =>
      (Polynomial.Chebyshev.S ℂ ((characterDegree lam i - 1 : ℕ) : ℤ)).comp
        (collisionPath y j))).det := by
  rw [collisionNumerator, AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPolynomial.aeval (collisionPath y)
      (Polynomial.aeval (MvPolynomial.X j)
        (Polynomial.Chebyshev.S ℂ ((characterDegree lam i - 1 : ℕ) : ℤ))) = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

theorem collisionNumerator_rectangle {m : ℕ} (N : ℕ) (y : Fin m → ℂ) :
    collisionNumerator (rectangleSignature m N) y = (Matrix.of (fun i j : Fin m =>
      (Polynomial.Chebyshev.S ℂ ((N + (m - i.val - 1) : ℕ) : ℤ)).comp
        (collisionPath y j))).det := by
  rw [collisionNumerator_explicit]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply]
  have hd : characterDegree (rectangleSignature m N) i - 1 = N + (m - i.val - 1) := by
    simp only [characterDegree, rectangleSignature]
    have := i.isLt
    omega
  rw [hd]

@[simp] theorem collisionPath_eval_zero {m : ℕ} (y : Fin m → ℂ) (j : Fin m) :
    (collisionPath y j).eval 0 = y j := by simp [collisionPath]

theorem eval_collisionPath_aeval {m : ℕ} (y : Fin m → ℂ)
    (p : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.aeval (collisionPath y) p).eval 0 = MvPolynomial.aeval y p := by
  change (Polynomial.aeval (0 : ℂ)) (MvPolynomial.aeval (collisionPath y) p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  change (MvPolynomial.aeval (fun i => (collisionPath y i).eval 0)) p = _
  simp only [collisionPath_eval_zero]

theorem collisionDenominator_product {m : ℕ} (y : Fin m → ℂ) :
    collisionDenominator y =
      ∏ i, ∏ j ∈ Finset.Ioi i, (collisionPath y i - collisionPath y j) := by
  simp only [collisionDenominator, spectralWeylAlternant_det_eq_vandermonde,
    descendingVandermondePolynomial, map_prod, map_sub, MvPolynomial.aeval_X]

theorem collisionDenominator_factor {m : ℕ} (y : Fin m → ℂ) :
    collisionDenominator y = Polynomial.X ^ collisionOrder y * collisionResidual y := by
  have he (i j : Fin m) : collisionPath y i - collisionPath y j =
      Polynomial.X ^ (if y i = y j then 1 else 0) *
        (if y i = y j then Polynomial.C ((i.val : ℂ) - (j.val : ℂ))
         else collisionPath y i - collisionPath y j) := by
    by_cases h : y i = y j
    · simp only [h, if_true, pow_one, collisionPath, Polynomial.C_sub]
      ring
    · simp [h]
  rw [collisionDenominator_product]
  calc
    _ = ∏ i, ∏ j ∈ Finset.Ioi i,
        Polynomial.X ^ (if y i = y j then 1 else 0) *
          (if y i = y j then Polynomial.C ((i.val : ℂ) - (j.val : ℂ))
           else collisionPath y i - collisionPath y j) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      exact he i j
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl

theorem collisionResidual_eval_zero_ne_zero {m : ℕ} (y : Fin m → ℂ) :
    (collisionResidual y).eval 0 ≠ 0 := by
  simp only [collisionResidual, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  by_cases h : y i = y j
  · simp only [h, if_true, Polynomial.eval_C]
    apply sub_ne_zero.mpr
    intro hij
    have hv : i.val = j.val := Nat.cast_injective hij
    have := Finset.mem_Ioi.mp hj
    exact (ne_of_lt this) (Fin.ext hv)
  · simpa [h] using sub_ne_zero.mpr h

theorem collisionDenominator_coeff_lower {m : ℕ} (y : Fin m → ℂ)
    {n : ℕ} (hn : n < collisionOrder y) :
    (collisionDenominator y).coeff n = 0 := by
  rw [collisionDenominator_factor, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le_of_lt hn]

theorem collisionDenominator_coeff_order {m : ℕ} (y : Fin m → ℂ) :
    (collisionDenominator y).coeff (collisionOrder y) = (collisionResidual y).eval 0 := by
  rw [collisionDenominator_factor, Polynomial.coeff_X_pow_mul']
  simp only [le_refl, if_true, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]

theorem collisionDenominator_coeff_order_ne_zero {m : ℕ} (y : Fin m → ℂ) :
    (collisionDenominator y).coeff (collisionOrder y) ≠ 0 := by
  rw [collisionDenominator_coeff_order]
  exact collisionResidual_eval_zero_ne_zero y

theorem collision_denominator_derivative_formula {m : ℕ} (y : Fin m → ℂ) :
    iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionDenominator y).eval t) 0 =
      ((collisionOrder y).factorial : ℂ) *
        ∏ i, ∏ j ∈ Finset.Ioi i,
          if y i = y j then (i.val : ℂ) - (j.val : ℂ) else y i - y j := by
  simp only [Collision.iteratedDeriv_polynomial, Collision.eval_iterate_derivative_zero,
    collisionDenominator_coeff_order, collisionResidual, Polynomial.eval_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

theorem collisionOrder_le_pairs {m : ℕ} (y : Fin m → ℂ) :
    collisionOrder y ≤ m * (m - 1) / 2 := by
  have hcount : (∑ i : Fin m, (Finset.Ioi i).card) = m * (m - 1) / 2 := by
    calc
      _ = ∑ i : Fin m, i.rev.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.card_Ioi, Fin.val_rev]
        omega
      _ = ∑ i : Fin m, i.val := Equiv.sum_comp Fin.revPerm (fun i => i.val)
      _ = _ := by
        exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m).trans (Finset.sum_range_id m)
  rw [← hcount]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _j ∈ Finset.Ioi i, 1 := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs <;> omega
    _ = _ := by simp

theorem collisionOrder_constant (m : ℕ) (a : ℂ) :
    collisionOrder (fun _ : Fin m => a) = m * (m - 1) / 2 := by
  have he : collisionOrder (fun _ : Fin m => a) = ∑ i : Fin m, (Finset.Ioi i).card := by
    simp [collisionOrder]
  rw [he]
  calc
    _ = ∑ i : Fin m, i.rev.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.card_Ioi, Fin.val_rev]
      omega
    _ = ∑ i : Fin m, i.val := Equiv.sum_comp Fin.revPerm (fun i => i.val)
    _ = _ := by
      exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) m).trans (Finset.sum_range_id m)

theorem collision_polynomial_identity {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) :
    collisionDenominator y * MvPolynomial.aeval (collisionPath y) (gtSpectralPolynomial lam) =
      collisionNumerator lam y := by
  rw [collisionDenominator, ← map_mul, gtSpectralPolynomial_alternant]
  rfl

/-- The exact finite derivative quotient, valid at every repeated spectral tuple. -/
theorem gtSpectralPolynomial_lhopital {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) :
    MvPolynomial.aeval y (gtSpectralPolynomial lam) =
      iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionNumerator lam y).eval t) 0 /
      iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionDenominator y).eval t) 0 := by
  rw [← eval_collisionPath_aeval]
  exact Collision.polynomial_lhopital (collision_polynomial_identity lam y)
    (fun _ hn => collisionDenominator_coeff_lower y hn)
    (collisionDenominator_coeff_order_ne_zero y)

theorem collision_denominator_derivative_ne_zero {m : ℕ} (y : Fin m → ℂ) :
    iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionDenominator y).eval t) 0 ≠ 0 :=
  Collision.iteratedDeriv_denominator_ne_zero (collisionDenominator_coeff_order_ne_zero y)

theorem collision_lower_derivatives_vanish {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) {n : ℕ} (hn : n < collisionOrder y) :
    iteratedDeriv n (fun t : ℂ => (collisionNumerator lam y).eval t) 0 = 0 ∧
      iteratedDeriv n (fun t : ℂ => (collisionDenominator y).eval t) 0 = 0 :=
  Collision.lower_iteratedDeriv_vanish (collision_polynomial_identity lam y)
    (fun _ hn => collisionDenominator_coeff_lower y hn) hn

/-- This quotient recovers the actual GT character, with no regularity hypothesis. -/
theorem gtSymplecticSchur_lhopital {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    gtSymplecticSchur lam x =
      iteratedDeriv (collisionOrder (spectralCoordinate x))
        (fun t : ℂ => (collisionNumerator lam (spectralCoordinate x)).eval t) 0 /
      iteratedDeriv (collisionOrder (spectralCoordinate x))
        (fun t : ℂ => (collisionDenominator (spectralCoordinate x)).eval t) 0 := by
  rw [← eval_gtSpectralPolynomial]
  exact gtSpectralPolynomial_lhopital lam (spectralCoordinate x)

/-- Pole cancellation agrees with the limit of the original spectral quotient. -/
theorem gtSpectralPolynomial_collision_limit {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) :
    Filter.Tendsto (fun t : ℂ => (collisionNumerator lam y).eval t /
        (collisionDenominator y).eval t)
      (nhdsWithin 0 {0}ᶜ) (nhds (MvPolynomial.aeval y (gtSpectralPolynomial lam))) := by
  rw [← eval_collisionPath_aeval]
  exact Collision.polynomial_quotient_tendsto (collisionOrder y)
    (collision_polynomial_identity lam y) (collisionDenominator_factor y)
    (collisionResidual_eval_zero_ne_zero y)

/-- A total derivative formula; the denominator is nonzero at its stated order. -/
def spectralLhopitalQuotient {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) : ℂ :=
  iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionNumerator lam y).eval t) 0 /
    iteratedDeriv (collisionOrder y) (fun t : ℂ => (collisionDenominator y).eval t) 0

theorem spectralLhopitalQuotient_eq_eval {m N : ℕ} (lam : RectanglePartition m N)
    (y : Fin m → ℂ) :
    spectralLhopitalQuotient lam y = MvPolynomial.aeval y (gtSpectralPolynomial lam) :=
  (gtSpectralPolynomial_lhopital lam y).symm

theorem spectralLhopitalQuotient_eq_character {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → ℂˣ) :
    spectralLhopitalQuotient lam (spectralCoordinate x) = gtSymplecticSchur lam x :=
  (gtSymplecticSchur_lhopital lam x).symm

theorem continuous_spectralLhopitalQuotient {m N : ℕ} (lam : RectanglePartition m N) :
    Continuous (spectralLhopitalQuotient lam) := by
  change Continuous (fun y => spectralLhopitalQuotient lam y)
  simp_rw [spectralLhopitalQuotient_eq_eval]
  exact MvPolynomial.continuous_eval _

end BaileyKeating.TypeC
