import BaileyKeating.OrthogonalPivotForms
import BaileyKeating.SourceBalanceForms

/-! # The corrected integral triangular equations in free and pivot coordinates -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def scaledAssemble (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) (z : Option (Fin (k-1)) → R) : CellVector (2*(k*β)-1) R :=
  sourceAssemble hk hβ hq u (fun p => (pivotScale ε p : R)*z p)

@[simp] theorem sourceRestrict_scaledAssemble (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R) : sourceRestrict (scaledAssemble ε hk hβ hq u z)=u :=
  sourceRestrict_assemble hk hβ hq u _

theorem weightedBalance_scaledAssemble (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R) (i : ℕ) :
    weightedCellBalance R ε i (scaledAssemble ε hk hβ hq u z)=
      weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0)+
        (if i=0 then 2*z none else 0)+BaileyKeating.boundaryValue z i-
          BaileyKeating.boundaryValue z (i+1) := by
  classical
  rw [scaledAssemble,sourceAssemble_decomposition,map_add,map_sum]
  change weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0)+
    (∑ p,weightedCellBalance R ε i (scaledPivotVector ε hk hβ hq p (z p)))=_
  rw [Fintype.sum_option]
  simp only [weightedCellBalance_single_none,weightedCellBalance_single_some,
    Finset.sum_sub_distrib,BaileyKeating.sum_boundary_delta]
  ring

theorem scaledAssemble_restrict (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (v : CellVector (2*(k*β)-1) R) :
    scaledAssemble ε hk hβ hq (sourceRestrict v)
      (fun p => (pivotScale ε p : R)*v (balancePivotCell hk hβ hq p))=v := by
  unfold scaledAssemble
  have he : (fun p => (pivotScale ε p : R)*((pivotScale ε p : R)*v (balancePivotCell hk hβ hq p)))=
      fun p => v (balancePivotCell hk hβ hq p) := by
    funext p
    have hs : (pivotScale ε p : R)^2=1 := by
      have h := congrArg (Int.castRingHom R) (pivotScale_sq ε p)
      simpa only [map_pow,map_one] using h
    rw [← mul_assoc,← pow_two,hs,one_mul]
  rw [he]
  exact sourceAssemble_restrict hk hβ hq v

section Domain
variable [IsDomain R] [CharZero R]

theorem weightedCellBalance_eq_zero_iff (ε : Fin (2*(k*β)) → Bool) (i : ℕ)
    (v : CellVector (2*(k*β)-1) R) :
    weightedCellBalance R ε i v=0 ↔ cellSectorBalance R ε i v=0 := by
  rw [weightedCellBalance_apply,mul_eq_zero]
  have hs : (balanceRowSign ε β i : R)^2=1 := by exact_mod_cast balanceRowSign_sq ε β i
  have hn : (balanceRowSign ε β i : R)≠0 := by
    intro h
    rw [h,zero_pow (by omega)] at hs
    exact zero_ne_one hs
  simp only [hn,false_or]

theorem normalizedBalance_scaledAssemble (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R) :
    normalizedBalanceLinear R ε (scaledAssemble ε hk hβ hq u z)=
      normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)+z none := by
  classical
  rw [scaledAssemble,sourceAssemble_decomposition,map_add,map_sum]
  change normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)+
    (∑ p,normalizedBalanceLinear R ε (scaledPivotVector ε hk hβ hq p (z p)))=_
  rw [Fintype.sum_option]
  simp only [normalizedBalance_single_none,normalizedBalance_single_some,Finset.sum_const_zero,add_zero]

omit [IsDomain R] [CharZero R] in
theorem sum_fin_last_of_first_zero (k : ℕ) (hk : 0<k) (f : ℕ → R)
    (hf : ∀ i,i+1<k → f i=0) : (∑ i : Fin k,f i.val)=f (k-1) := by
  rw [Fin.sum_univ_eq_sum_range f k,← Nat.sub_add_cancel hk,sum_range_succ]
  have hz : (∑ i ∈ range (k-1),f i)=0 := by
    apply sum_eq_zero
    intro i hi
    exact hf i (by have := mem_range.mp hi; omega)
  rw [hz,zero_add]
  congr 1

/-- The first k-1 weighted equations and the normalized total are equivalent to all k source equations. -/
theorem ringSectorBalanced_normalized_iff (ε : Fin (2*(k*β)) → Bool) (hk : 0<k)
    (v : CellVector (2*(k*β)-1) R) :
    RingSectorBalanced k β ε (extendCellVector v) ↔
      (∀ i,i+1<k → weightedCellBalance R ε i v=0) ∧ normalizedBalanceLinear R ε v=0 := by
  constructor
  · intro hv
    have hw (i : ℕ) (hi : i<k) : weightedCellBalance R ε i v=0 :=
      (weightedCellBalance_eq_zero_iff ε i v).mpr (by
        simpa only [cellSectorBalance_apply] using hv ⟨i,hi⟩)
    refine ⟨fun i hi => hw i (by omega),?_⟩
    apply mul_left_cancel₀ (two_ne_zero : (2 : R)≠0)
    rw [mul_zero,normalizedBalance_twice]
    exact sum_eq_zero (fun i _ => hw i.val i.isLt)
  · rintro ⟨hf,ht⟩ i
    have hs := normalizedBalance_twice ε v
    rw [ht,mul_zero] at hs
    change 0=(∑ j : Fin k,weightedCellBalance R ε j.val v) at hs
    rw [sum_fin_last_of_first_zero k hk _ hf] at hs
    rw [← cellSectorBalance_apply]
    apply (weightedCellBalance_eq_zero_iff ε i.val v).mp
    by_cases hi : i.val+1<k
    · exact hf i.val hi
    · have he : i.val=k-1 := by have := i.isLt; omega
      rw [he]
      exact hs.symm
end Domain
end BaileyKeating.Orthogonal
