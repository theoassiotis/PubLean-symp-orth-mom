import BaileyKeating.OrthogonalBalanceParity

/-! # A nonsingular coordinate complement for every orthogonal sign sector

Use the row-one odd anchor and the internal boundary rows. The printed final
even-row pivot can have zero coefficient and is deliberately retained as free.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

def IsBalancePivot (k β : ℕ) (c : ReducedCell (2*(k*β)-1)) : Prop :=
  (c.val.1.val=1 ∧ c.val.2.val=0) ∨
    ∃ n,0<n ∧ n<k ∧ c.val.1.val=4*n*β-2 ∧ c.val.2.val=0

def BalanceFreeCell (k β : ℕ) := {c : ReducedCell (2*(k*β)-1) // ¬IsBalancePivot k β c}
def BalancePivotCell (k β : ℕ) := {c : ReducedCell (2*(k*β)-1) // IsBalancePivot k β c}

noncomputable instance (k β : ℕ) : Fintype (BalanceFreeCell k β) := by
  classical
  unfold BalanceFreeCell
  infer_instance
noncomputable instance (k β : ℕ) : Fintype (BalancePivotCell k β) := by
  classical
  unfold BalancePivotCell
  infer_instance

variable {k β n : ℕ}

def anchorPivot (hq : 2≤k*β) : ReducedCell (2*(k*β)-1) :=
  reducedCellOfFree (r := 1) (j := 0) (by unfold FreeCell; omega)

def boundaryPivot (hβ : 0<β) (hn : 0<n) (hnk : n<k) : ReducedCell (2*(k*β)-1) :=
  reducedCellOfFree (r := 4*n*β-2) (j := 0) (by
    have hp : 0<n*β := Nat.mul_pos hn hβ
    have hs : k*β=n*β+(k-n)*β := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    have hd : 0<(k-n)*β := Nat.mul_pos (by omega) hβ
    have he : 4*n*β=4*(n*β) := by ring
    unfold FreeCell
    omega)

def balancePivotCell (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Option (Fin (k-1)) → ReducedCell (2*(k*β)-1)
  | none => anchorPivot hq
  | some i => boundaryPivot hβ (n := i.val+1) (by omega) (by have := i.isLt; omega)

theorem balancePivotCell_injective (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Function.Injective (balancePivotCell hk hβ hq) := by
  intro a b h
  have hr := congrArg (fun c : ReducedCell (2*(k*β)-1) => c.val.1.val) h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      change 1=4*(j.val+1)*β-2 at hr
      have hp : 0<(j.val+1)*β := Nat.mul_pos (by omega) hβ
      have he : 4*(j.val+1)*β=4*((j.val+1)*β) := by ring
      omega
  | some i =>
    cases b with
    | none =>
      change 4*(i.val+1)*β-2=1 at hr
      have hp : 0<(i.val+1)*β := Nat.mul_pos (by omega) hβ
      have he : 4*(i.val+1)*β=4*((i.val+1)*β) := by ring
      omega
    | some j =>
      change 4*(i.val+1)*β-2=4*(j.val+1)*β-2 at hr
      have hi : 0<(i.val+1)*β := Nat.mul_pos (by omega) hβ
      have hj : 0<(j.val+1)*β := Nat.mul_pos (by omega) hβ
      have ei : 4*(i.val+1)*β=4*((i.val+1)*β) := by ring
      have ej : 4*(j.val+1)*β=4*((j.val+1)*β) := by ring
      have he : (i.val+1)*β=(j.val+1)*β := by omega
      have hv := Nat.eq_of_mul_eq_mul_right hβ he
      congr 1
      exact Fin.ext (by omega)

theorem isBalancePivot_iff_mem_range (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (c : ReducedCell (2*(k*β)-1)) :
    IsBalancePivot k β c ↔ c∈Set.range (balancePivotCell hk hβ hq) := by
  constructor
  · rintro (⟨hr,hj⟩ | ⟨n,hn,hnk,hr,hj⟩)
    · refine ⟨none,?_⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext hr.symm) (Fin.ext hj.symm)
    · refine ⟨some ⟨n-1,by omega⟩,?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · change 4*(n-1+1)*β-2=c.val.1.val
        rw [Nat.sub_add_cancel hn]
        exact hr.symm
      · exact hj.symm
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some i => exact Or.inr ⟨i.val+1,by omega,by have := i.isLt; omega,rfl,rfl⟩

def balancePivotEquiv (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Option (Fin (k-1)) ≃ BalancePivotCell k β :=
  Equiv.ofBijective
    (fun i => ⟨balancePivotCell hk hβ hq i,
      (isBalancePivot_iff_mem_range hk hβ hq _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => balancePivotCell_injective hk hβ hq (congrArg Subtype.val h),
      fun c => by
        obtain ⟨i,hi⟩ := (isBalancePivot_iff_mem_range hk hβ hq c.val).mp c.property
        exact ⟨i,Subtype.ext hi⟩⟩

@[simp] theorem balancePivotEquiv_val (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (i : Option (Fin (k-1))) : (balancePivotEquiv hk hβ hq i).val=balancePivotCell hk hβ hq i := rfl

theorem card_balanceFreeCell (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Fintype.card (BalanceFreeCell k β)=(k*β)*(2*(k*β)-1)-k := by
  classical
  have hp : Fintype.card (BalancePivotCell k β)=k := by
    rw [← Fintype.card_congr (balancePivotEquiv hk hβ hq)]
    simp only [Fintype.card_option,Fintype.card_fin]
    omega
  change Fintype.card {c : ReducedCell (2*(k*β)-1) // ¬IsBalancePivot k β c}=_
  rw [Fintype.card_subtype_compl,card_reducedCell]
  exact congrArg (fun n => (k*β)*(2*(k*β)-1)-n) hp
end BaileyKeating.Orthogonal
