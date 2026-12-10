import BaileyKeating.EvenPolePolynomiality

/-! # Polynomial tails for rational series with poles at +1 and -1

An explicit finite partial-fraction expansion is evaluated on an even affine
index. The polynomial part disappears at a proved cutoff, leaving an
explicit polynomial. This is the scalar terminal stage of phase elimination.
-/

noncomputable section
namespace BaileyKeating.Polynomiality
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]

def rationalPoleSeries {ι : Type*} (s : Finset ι) (T : K[X])
    (B lambda : ι → K) (r : ι → ℕ) : PowerSeries K :=
  (T : PowerSeries K) + ∑ i ∈ s, PowerSeries.C (B i) * poleSeries (lambda i) (r i+1)

def rationalPoleTailPolynomial {ι : Type*} (s : Finset ι)
    (B lambda : ι → K) (r : ι → ℕ) (a b : ℤ) : K[X] :=
  ∑ i ∈ s, C (B i * (lambda i)^b) * poleCoefficientPolynomial a b (r i)

theorem affine_index_gt_degree (a b : ℤ) (ha : 0 < a) (N d : ℕ)
    (hN : (-b).toNat + d + 1 ≤ N) : d < (a*(N : ℤ)+b).toNat := by
  have hn : 0 ≤ (N : ℤ) := Int.natCast_nonneg N
  have hmul : (N : ℤ) ≤ a*(N : ℤ) := by nlinarith
  have hb : -b ≤ ((-b).toNat : ℤ) := by omega
  omega

/-- The scalar partial-fraction tail is polynomial on every even positive
affine ray. The cutoff also removes the entire polynomial part. -/
theorem rationalPoleSeries_coeff_even_affine {ι : Type*}
    (s : Finset ι) (T : K[X]) (B lambda : ι → K) (r : ι → ℕ)
    (hroot : ∀ i ∈ s, lambda i = 1 ∨ lambda i = -1)
    (a b : ℤ) (ha : 0 < a) (heven : Even a) (N : ℕ)
    (hN : (-b).toNat + T.natDegree + 1 ≤ N) :
    (rationalPoleSeries s T B lambda r).coeff ((a*(N : ℤ)+b).toNat) =
      (rationalPoleTailPolynomial s B lambda r a b).eval (N : K) := by
  classical
  have hbound : (-b).toNat ≤ N := by omega
  have hT : T.coeff ((a*(N : ℤ)+b).toNat) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (affine_index_gt_degree a b ha N T.natDegree hN)
  simp only [rationalPoleSeries, map_add, map_sum, Polynomial.coeff_coe,
    PowerSeries.coeff_C_mul, hT, zero_add, rationalPoleTailPolynomial,
    Polynomial.eval_finset_sum, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro i hi
  rcases hroot i hi with hp | hm
  · rw [hp, positive_pole_coeff_eventual a b ha (r i) N hbound, one_zpow, mul_one]
  · rw [hm, negative_pole_coeff_eventual a b ha heven (r i) N hbound,
      eval_mul, eval_C, mul_assoc]

end BaileyKeating.Polynomiality
