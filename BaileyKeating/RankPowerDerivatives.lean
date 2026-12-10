import BaileyKeating.PolynomialCollision
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

/-! # Polynomial rank factors produced by finite differentiation

Differentiating a Laurent monomial with exponent a*N+b produces an explicit
polynomial factor in N and retains a Laurent monomial with moving exponent.
The statement retains that exponent rather than asserting polynomiality of
the resulting Fourier coefficients.
-/

noncomputable section
namespace BaileyKeating.Collision
open Polynomial Finset

def rankPowerDerivativePolynomial (a b : ℤ) (r : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range r,
    (Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (b : ℂ) - Polynomial.C (j : ℂ))

theorem rankPowerDerivativePolynomial_eval (a b : ℤ) (r N : ℕ) :
    (rankPowerDerivativePolynomial a b r).eval (N : ℂ) =
      ∏ j ∈ Finset.range r, (((a * (N : ℤ) + b : ℤ) : ℂ) - (j : ℂ)) := by
  simp only [rankPowerDerivativePolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem rankPowerDerivativePolynomial_degree_le (a b : ℤ) (r : ℕ) :
    (rankPowerDerivativePolynomial a b r).natDegree ≤ r := by
  unfold rankPowerDerivativePolynomial
  calc
    _ ≤ ∑ j ∈ Finset.range r,
        (Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (b : ℂ) -
          Polynomial.C (j : ℂ)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range r, 1 := by
      apply Finset.sum_le_sum
      intro j _
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · simpa only [Polynomial.natDegree_X] using
            Polynomial.natDegree_C_mul_le (a : ℂ) (Polynomial.X : ℂ[X])
        · simp
      · simp
    _ = _ := by simp

/-- Exact all-rank differentiation formula, retaining the N-dependent exponent. -/
theorem iteratedDeriv_rank_zpow (a b : ℤ) (r N : ℕ) (x : ℂ) :
    iteratedDeriv r (fun z : ℂ => z ^ (a * (N : ℤ) + b)) x =
      (rankPowerDerivativePolynomial a b r).eval (N : ℂ) *
        x ^ (a * (N : ℤ) + b - (r : ℤ)) := by
  rw [rankPowerDerivativePolynomial_eval]
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_zpow (a * (N : ℤ) + b) r isOpen_univ (x := x) (Set.mem_univ x)

theorem normalized_rank_derivative_polynomial (a b : ℤ) (r : ℕ) (x : ℂ)
    (hx : x ≠ 0) :
    ∃ p : ℂ[X], ∀ N : ℕ,
      iteratedDeriv r (fun z : ℂ => z ^ (a * (N : ℤ) + b)) x /
        x ^ (a * (N : ℤ) + b - (r : ℤ)) = p.eval (N : ℂ) := by
  refine ⟨rankPowerDerivativePolynomial a b r, fun N => ?_⟩
  rw [iteratedDeriv_rank_zpow, mul_div_cancel_right₀ _ (zpow_ne_zero _ hx)]

end BaileyKeating.Collision
