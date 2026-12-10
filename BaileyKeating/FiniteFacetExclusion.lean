import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Set.Card
import BaileyKeating.PositiveQuasipolynomials

/-! # Exact finite exclusion of zero facets -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset

theorem mem_finite_inf {A I : Type*} [Fintype A] [DecidableEq A] (t : Finset I)
    (S : I → Finset A) (a : A) : a∈t.inf S ↔ ∀ i∈t,a∈S i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp only [Finset.inf_insert,Finset.inf_eq_inter,Finset.mem_inter,
      ih,Finset.forall_mem_insert]

theorem card_excluding_facets {A I : Type*} [Finite A] [Fintype I] (p : I → A → Prop) :
    (Nat.card {a : A // ∀ i,¬p i a} : ℚ)=
      ∑ t : (Finset.univ : Finset I).powerset,
        (-1 : ℚ)^t.val.card*(Nat.card {a : A // ∀ i∈t.val,p i a} : ℚ) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let S : I → Finset A := fun i => Finset.univ.filter (p i)
  have hall : (Finset.univ.inf (fun i => (S i)ᶜ))=Finset.univ.filter (fun a => ∀ i,¬p i a) := by
    ext a
    simp only [mem_finite_inf,Finset.mem_univ,true_implies,Finset.mem_compl,Finset.mem_filter,
      true_and,S]
  have hinter (t : Finset I) : t.inf S=Finset.univ.filter (fun a => ∀ i∈t,p i a) := by
    ext a
    simp only [mem_finite_inf,Finset.mem_filter,Finset.mem_univ,true_and,S]
  have h := Finset.inclusion_exclusion_sum_inf_compl (Finset.univ : Finset I) S (fun _ => (1 : ℚ))
  rw [hall] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hinter,zsmul_eq_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [h]
  exact (Finset.sum_attach _ _).symm

end BaileyKeating.Ehrhart
