import BaileyKeating.RankTwoReducedPatterns
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Polynomiality for the first symplectic moment of moments -/

noncomputable section
namespace BaileyKeating
open Finset Polynomial

theorem sum_triangular_real (n : ℕ) :
    (∑ j ∈ range n, ((j : ℝ)+1)) = (n : ℝ)*((n : ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem real_card_triangular (N : ℕ) :
    (Nat.card (Σ b : Fin (N+1), Fin (b.val+1)) : ℝ) = ((N : ℝ)+1)*((N : ℝ)+2)/2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  change (∑ b : Fin (N+1), ((b.val : ℝ)+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ)+1)) (N+1), sum_triangular_real]
  push_cast
  ring

theorem momentSp_one_one (N : ℕ) :
    Analytic.momentSp N 1 1 = ((N : ℝ)+1)*((N : ℝ)+2)/2 := by
  rw [Analytic.momentSp_eq_printed_count,
    ← Nat.card_congr (uniformPrintedEquiv N 1 1),
    ← Nat.card_congr (triangularISpEquiv N), real_card_triangular]

def firstSymplecticMomentPolynomial : ℝ[X] := (X+1)*(X+2)*C (1/2)

@[simp] theorem firstSymplecticMomentPolynomial_eval (N : ℕ) :
    firstSymplecticMomentPolynomial.eval (N : ℝ) = Analytic.momentSp N 1 1 := by
  rw [momentSp_one_one]
  simp only [firstSymplecticMomentPolynomial, eval_mul, eval_add, eval_X, eval_one, eval_ofNat, eval_C]
  ring

/-- A complete all-`N` polynomiality statement for the first case; general `k,beta` is separate. -/
theorem exists_firstSymplecticMomentPolynomial :
    ∃ p : ℝ[X], ∀ N : ℕ, p.eval (N : ℝ) = Analytic.momentSp N 1 1 :=
  ⟨firstSymplecticMomentPolynomial, firstSymplecticMomentPolynomial_eval⟩

end BaileyKeating
