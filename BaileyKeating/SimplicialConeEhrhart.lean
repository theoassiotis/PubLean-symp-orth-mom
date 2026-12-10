import BaileyKeating.SimplicialConeParallelepiped
import BaileyKeating.EhrhartWeakCompositions
import BaileyKeating.EhrhartRationalSeries

/-! # All-rank quasipolynomiality for equally graded simplicial cones

This is the rational-simplex counting step: rays have a common positive
integer height, and are linearly independent. The finite parallelepiped
and all residue-class polynomials are constructed in the proof.
-/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ : Type*} [Fintype κ] {d : ℕ}

def ConeHeightFiber (A : Matrix κ (Fin (d+1)) ℤ) (height : κ) (N : ℕ) :=
  {z : integerRayCone A // z.val height = (N : ℤ)}

def parallelepipedHeight (A : Matrix κ (Fin (d+1)) ℤ) (height : κ)
    (b : fundamentalParallelepiped A) : ℕ := (b.val height).toNat

omit [Fintype κ] in
theorem parallelepipedHeight_cast (A : Matrix κ (Fin (d+1)) ℤ) (height : κ) (h : ℕ)
    (hh : 0 < h) (hheight : ∀ i, A height i = (h : ℤ)) (b : fundamentalParallelepiped A) :
    (parallelepipedHeight A height b : ℤ) = b.val height :=
  Int.toNat_of_nonneg (fundamentalParallelepiped_height_bounds A height h hh hheight b.property).1

omit [Fintype κ] in
theorem parallelepipedHeight_lt (A : Matrix κ (Fin (d+1)) ℤ) (height : κ) (h : ℕ)
    (hh : 0 < h) (hheight : ∀ i, A height i = (h : ℤ)) (b : fundamentalParallelepiped A) :
    parallelepipedHeight A height b < h*(d+1) := by
  have he := (fundamentalParallelepiped_height_bounds A height h hh hheight b.property).2
  rw [← parallelepipedHeight_cast A height h hh hheight b] at he
  simp only [Fintype.card_fin] at he
  exact_mod_cast he

def coneHeightFiberEquiv (A : Matrix κ (Fin (d+1)) ℤ)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) :
    ConeHeightFiber A height N ≃
      Σ b : fundamentalParallelepiped A,
        {n : Fin (d+1) → ℕ // parallelepipedHeight A height b+h*(∑ i, n i)=N} := by
  let e := integerRayConeEquiv A hA
  let p := fun b : fundamentalParallelepiped A × (Fin (d+1) → ℕ) =>
    parallelepipedHeight A height b.1+h*(∑ i, b.2 i)=N
  have hp (b : fundamentalParallelepiped A × (Fin (d+1) → ℕ)) :
      p b ↔ (e b).val height=(N : ℤ) := by
    change _ ↔ b.1.val height+integerCombination A b.2 height=(N : ℤ)
    rw [integerCombination_height A height h hheight,
      ← parallelepipedHeight_cast A height h hh hheight b.1]
    exact_mod_cast (Iff.rfl : p b ↔ p b)
  exact (e.subtypeEquiv hp).symm.trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun (b : fundamentalParallelepiped A) (n : Fin (d+1) → ℕ) =>
      parallelepipedHeight A height b+h*(∑ i, n i)=N))

theorem coneHeightFiber_finite (A : Matrix κ (Fin (d+1)) ℤ)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) : Finite (ConeHeightFiber A height N) := by
  haveI (b : fundamentalParallelepiped A) :
      Finite {n : Fin (d+1) → ℕ // parallelepipedHeight A height b+h*(∑ i, n i)=N} :=
    weightedComposition_finite d h _ N hh
  exact Finite.of_equiv _ (coneHeightFiberEquiv A hA height h hh hheight N).symm

theorem coneHeightFiber_card_eq_coeff_sum (A : Matrix κ (Fin (d+1)) ℤ)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i = (h : ℤ)) (N : ℕ) :
    (Nat.card (ConeHeightFiber A height N) : ℚ) =
      ∑ b : fundamentalParallelepiped A,
        PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℚ)^(parallelepipedHeight A height b)*periodicPole h d) := by
  classical
  letI : Fintype (fundamentalParallelepiped A) := Fintype.ofFinite _
  haveI (b : fundamentalParallelepiped A) :
      Finite {n : Fin (d+1) → ℕ // parallelepipedHeight A height b+h*(∑ i, n i)=N} :=
    weightedComposition_finite d h _ N hh
  rw [Nat.card_congr (coneHeightFiberEquiv A hA height h hh hheight N),Nat.card_sigma,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [natCard_weighted_compositions d h _ N hh,PowerSeries.coeff_X_pow_mul']
  by_cases hb : parallelepipedHeight A height b ≤ N
  · rw [if_pos hb,periodicPole_coeff h d _ hh]
    by_cases hd : h ∣ N-parallelepipedHeight A height b <;> simp only [hb,hd,and_self,
      and_false,if_true,if_false,Nat.cast_zero]
  · simp only [hb,false_and,if_false,Nat.cast_zero]

/-- Ehrhart quasipolynomiality for a simplicial cone slice at every rank. -/
theorem coneHeightFiber_quasipolynomial (A : Matrix κ (Fin (d+1)) ℤ)
    (hA : Function.Injective (realRayMap A)) (height : κ) (h : ℕ) (hh : 0 < h)
    (hheight : ∀ i, A height i = (h : ℤ)) :
    ∃ E : Fin h → ℚ[X], ∀ N : ℕ,
      (Nat.card (ConeHeightFiber A height N) : ℚ) =
        (E ⟨N%h,Nat.mod_lt N hh⟩).eval (N : ℚ) := by
  classical
  letI : Fintype (fundamentalParallelepiped A) := Fintype.ofFinite _
  refine ⟨fun a => ∑ b : fundamentalParallelepiped A,
    periodicPoleConstituent h d (parallelepipedHeight A height b) a,fun N => ?_⟩
  rw [coneHeightFiber_card_eq_coeff_sum A hA height h hh hheight N]
  simp only [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact shifted_periodic_pole_quasipolynomial h d _ hh
    (parallelepipedHeight_lt A height h hh hheight b) N

end BaileyKeating.Ehrhart
