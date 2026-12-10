import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Topology.Algebra.Polynomial

/-! # Finite-order cancellation at a polynomial collision

The derivative quotient is proved from a division-free identity.  In particular,
the numerator and denominator are differentiated as whole polynomials.
-/

noncomputable section
namespace BaileyKeating.Collision
open Polynomial Filter Topology

theorem eval_iterate_derivative_zero (p : ℂ[X]) (r : ℕ) :
    (Polynomial.derivative^[r] p).eval 0 = (r.factorial : ℂ) * p.coeff r := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [nsmul_eq_mul, Nat.descFactorial_self]

theorem iteratedDeriv_polynomial (p : ℂ[X]) (r : ℕ) :
    iteratedDeriv r (fun t : ℂ => p.eval t) =
      fun t => (Polynomial.derivative^[r] p).eval t := by
  induction r with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact Polynomial.deriv _

theorem coeff_mul_of_vanishing {D Q : ℂ[X]} {r : ℕ}
    (hD : ∀ n < r, D.coeff n = 0) :
    (D * Q).coeff r = D.coeff r * Q.eval 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, 0)]
  · rw [Polynomial.coeff_zero_eq_eval_zero]
  · intro ij hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    have hi : ij.1 < r := by
      by_contra h
      have he : ij = (r, 0) := by ext <;> omega
      exact hne he
    rw [hD _ hi, zero_mul]
  · simp

/-- Exact finite L'Hôpital calculation, including a collision of order zero. -/
theorem polynomial_lhopital {A D Q : ℂ[X]} {r : ℕ}
    (hidentity : D * Q = A) (hD : ∀ n < r, D.coeff n = 0)
    (hlead : D.coeff r ≠ 0) :
    Q.eval 0 = iteratedDeriv r (fun t : ℂ => A.eval t) 0 /
      iteratedDeriv r (fun t : ℂ => D.eval t) 0 := by
  rw [iteratedDeriv_polynomial, iteratedDeriv_polynomial]
  simp only [eval_iterate_derivative_zero]
  rw [← hidentity, coeff_mul_of_vanishing hD]
  have hf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

theorem lower_iteratedDeriv_vanish {A D Q : ℂ[X]} {r : ℕ}
    (hidentity : D * Q = A) (hD : ∀ n < r, D.coeff n = 0)
    {n : ℕ} (hn : n < r) :
    iteratedDeriv n (fun t : ℂ => A.eval t) 0 = 0 ∧
      iteratedDeriv n (fun t : ℂ => D.eval t) 0 = 0 := by
  simp only [iteratedDeriv_polynomial, eval_iterate_derivative_zero]
  have hA : A.coeff n = 0 := by
    rw [← hidentity, coeff_mul_of_vanishing (fun j hj => hD j (hj.trans hn)), hD n hn,
      zero_mul]
  simp [hA, hD n hn]

/-- The derivative in the denominator is certified nonzero. -/
theorem iteratedDeriv_denominator_ne_zero {D : ℂ[X]} {r : ℕ}
    (hlead : D.coeff r ≠ 0) :
    iteratedDeriv r (fun t : ℂ => D.eval t) 0 ≠ 0 := by
  simp only [iteratedDeriv_polynomial, eval_iterate_derivative_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)) hlead

/-- The cancelled derivative quotient is also the actual punctured complex limit. -/
theorem polynomial_quotient_tendsto {A D Q R : ℂ[X]} (r : ℕ)
    (hidentity : D * Q = A) (hfactor : D = Polynomial.X ^ r * R)
    (hR : R.eval 0 ≠ 0) :
    Tendsto (fun t : ℂ => A.eval t / D.eval t) (𝓝[≠] 0) (𝓝 (Q.eval 0)) := by
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), R.eval t ≠ 0 :=
    (R.continuousAt.eventually_ne hR).filter_mono nhdsWithin_le_nhds
  have heq : (fun t : ℂ => A.eval t / D.eval t) =ᶠ[𝓝[≠] 0] (fun t => Q.eval t) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    have htne : t ≠ 0 := ht0
    have hd : D.eval t ≠ 0 := by
      rw [hfactor, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero r htne) ht
    rw [← hidentity, Polynomial.eval_mul, mul_div_cancel_left₀ _ hd]
  exact Q.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' heq.symm

end BaileyKeating.Collision
