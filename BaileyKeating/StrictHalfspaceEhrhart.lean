import BaileyKeating.IntegralHalfspaceEhrhart
import BaileyKeating.FiniteFacetExclusion

/-! # Positive Ehrhart theory with finitely many strict homogeneous facets -/
noncomputable section
namespace BaileyKeating.Ehrhart
open Finset Polynomial
variable {κ J I : Type} [Fintype κ] [Fintype I]

def facetHalfspaceRows (row : J → κ → ℤ) (facet : I → κ → ℤ) : J ⊕ I → κ → ℤ :=
  Sum.elim row (fun i => -facet i)

def facetHalfspaceIndices (s : Finset J) (t : Finset I) : Finset (J ⊕ I) := by
  classical
  exact s.image Sum.inl ∪ t.image Sum.inr

omit [Fintype I] in
theorem mem_facetHalfspaces (s : Finset J) (row : J → κ → ℤ) (facet : I → κ → ℤ)
    (t : Finset I) (x : κ → ℝ) :
    x∈(facetHalfspaceIndices s t).inf (fun r => linearHalfspaceCone (integerLinearForm (facetHalfspaceRows row facet r))) ↔
      x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) ∧
        ∀ i∈t,integerLinearForm (facet i) x≤0 := by
  classical
  simp only [facetHalfspaceIndices,Finset.inf_union,Finset.inf_image,Function.comp_apply,Submodule.mem_inf,
    Submodule.mem_finsetInf,facetHalfspaceRows,Sum.elim_inl,Sum.elim_inr,
    linearHalfspaceCone,Submodule.mem_mk]
  change ((∀ i∈s,0≤ integerLinearForm (row i) x) ∧
    ∀ i∈t,0≤ integerLinearForm (-facet i) x) ↔ _
  simp only [integerLinearForm_apply,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_nonneg]
  rfl

theorem strict_halfspaces_quasipolynomial_pos (s : Finset J) (row : J → κ → ℤ)
    (facet : I → κ → ℤ) (height : κ)
    (hnonneg : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),0≤x height)
    (hzero : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),x height=0 → x=0)
    (hfacet : ∀ x∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))),∀ i,0≤ integerLinearForm (facet i) x) :
    Polynomiality.PositiveQuasipolynomial (fun N =>
      (Nat.card {z : κ → ℤ // z height=(N : ℤ) ∧
        castLatticeVector z∈s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r))) ∧
        ∀ i,0 < integerLinearForm (facet i) (castLatticeVector z)} : ℚ)) := by
  classical
  let C := s.inf (fun r => linearHalfspaceCone (integerLinearForm (row r)))
  let Base (N : ℕ) := {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈C}
  let Face (t : Finset I) (N : ℕ) := {z : κ → ℤ // z height=(N : ℤ) ∧
    castLatticeVector z∈(facetHalfspaceIndices s t).inf
      (fun r => linearHalfspaceCone (integerLinearForm (facetHalfspaceRows row facet r)))}
  have hfaces (t : Finset I) : Polynomiality.PositiveQuasipolynomial (fun N => (Nat.card (Face t N) : ℚ)) := by
    apply integral_halfspaces_quasipolynomial_pos
    · intro x hx
      exact hnonneg x ((mem_facetHalfspaces s row facet t x).mp hx).1
    · intro x hx hz
      exact hzero x ((mem_facetHalfspaces s row facet t x).mp hx).1 hz
  let faceEquiv (t : Finset I) (N : ℕ) :
      {z : Base N // ∀ i∈t,integerLinearForm (facet i) (castLatticeVector z.val)=0} ≃ Face t N := {
    toFun := fun z => ⟨z.val.val,z.val.property.1,(mem_facetHalfspaces s row facet t _).mpr
      ⟨z.val.property.2,fun i hi => (z.property i hi).le⟩⟩
    invFun := fun z => ⟨⟨z.val,z.property.1,((mem_facetHalfspaces s row facet t _).mp z.property.2).1⟩,
      fun i hi => le_antisymm (((mem_facetHalfspaces s row facet t _).mp z.property.2).2 i hi)
        (hfacet _ ((mem_facetHalfspaces s row facet t _).mp z.property.2).1 i)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hsum := Polynomiality.PositiveQuasipolynomial.sum
    (fun t : (Finset.univ : Finset I).powerset => fun N => (-1 : ℚ)^t.val.card*(Nat.card (Face t.val N) : ℚ))
    (fun t => (hfaces t.val).mul_const ((-1 : ℚ)^t.val.card))
  obtain ⟨h,hh,E,hE⟩ := hsum
  refine ⟨h,hh,E,?_⟩
  intro N hN
  letI : Finite (Base N) := integral_halfspaces_slice_finite s row height hnonneg hzero N
  let strictEquiv : {z : Base N // ∀ i,¬integerLinearForm (facet i) (castLatticeVector z.val)=0} ≃
      {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈C ∧
        ∀ i,0 < integerLinearForm (facet i) (castLatticeVector z)} := {
    toFun := fun z => ⟨z.val.val,z.val.property.1,z.val.property.2,
      fun i => lt_of_le_of_ne (hfacet _ z.val.property.2 i) (Ne.symm (z.property i))⟩
    invFun := fun z => ⟨⟨z.val,z.property.1,z.property.2.1⟩,fun i => ne_of_gt (z.property.2.2 i)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  change (Nat.card {z : κ → ℤ // z height=(N : ℤ) ∧ castLatticeVector z∈C ∧
    ∀ i,0 < integerLinearForm (facet i) (castLatticeVector z)} : ℚ)=_
  rw [← Nat.card_congr strictEquiv]
  rw [card_excluding_facets]
  have he := hE N hN
  rw [← he]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.card_congr (faceEquiv t.val N)]

end BaileyKeating.Ehrhart
