import BaileyKeating.ReducedCellCardinality

/-! # Number of orthogonal reduced coordinates before eliminating the k balances -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

def reducedCellColumnEquiv (q : ℕ) :
    ReducedCell (2*q-1) ≃ Σ j : Fin q,Fin (4*(q-j.val)-3) where
  toFun c := ⟨⟨c.val.2.val,by have h := c.property; unfold FreeCell at h; omega⟩,
    ⟨c.val.1.val-2*c.val.2.val,by
      change c.val.1.val-2*c.val.2.val<4*(q-c.val.2.val)-3
      have h := c.property
      unfold FreeCell at h
      omega⟩⟩
  invFun p := reducedCellOfFree (m := 2*q-1) (r := p.2.val+2*p.1.val) (j := p.1.val)
    (by have hj := p.1.isLt; have hr := p.2.isLt; unfold FreeCell; omega)
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := c.property
      unfold FreeCell at h
      change c.val.1.val-2*c.val.2.val+2*c.val.2.val=c.val.1.val
      omega
    · rfl
  right_inv p := by
    rcases p with ⟨j,r⟩
    apply Sigma.ext
    · apply Fin.ext
      rfl
    · apply heq_of_eq
      apply Fin.ext
      change r.val+2*j.val-2*j.val=r.val
      omega

theorem sum_reducedColumnLengths (q : ℕ) :
    (∑ j : Fin q,(4*(q-j.val)-3))=q*(2*q-1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [ih,show 4*(q+1)-3=4*q+1 by omega,show 2*(q+1)-1=2*q+1 by omega]
    by_cases hq : q=0
    · simp [hq]
    · have h : q*(2*q-1)+q=2*q*q := by
        calc
          _ = q*((2*q-1)+1) := by ring
          _ = q*(2*q) := by congr 1; omega
          _ = _ := by ring
      nlinarith

theorem card_reducedCell (q : ℕ) : Fintype.card (ReducedCell (2*q-1))=q*(2*q-1) := by
  rw [Fintype.card_congr (reducedCellColumnEquiv q),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_reducedColumnLengths q

theorem finrank_reducedCellVector (q : ℕ) :
    Module.finrank ℝ (CellVector (2*q-1) ℝ)=q*(2*q-1) := by
  rw [Module.finrank_pi,card_reducedCell]
end BaileyKeating.Orthogonal
