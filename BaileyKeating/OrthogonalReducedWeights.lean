import BaileyKeating.OrthogonalMagnitudeReduction

/-! # Homogeneous signed weights after removing the orthogonal forced triangle -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

theorem rowSum_restoreMagnitude {m N : ℕ} {y : Grid}
    (h : ReducedPattern (m-1) N y) {t : ℕ} (ht : t≤2*m-1) :
    rowSum (restoreMagnitude m N y) t = ((t-(m-1) : ℕ) : ℤ)*N+rowSum y t := by
  by_cases hz : t=0
  · subst t
    simp only [rowSum_zero,Nat.zero_sub,Nat.cast_zero,zero_mul,add_zero]
  by_cases hl : t≤2*(m-1)
  · have he : rowSum (restoreMagnitude m N y) t=rowSum (restore (m-1) N y) t := by
      apply sum_congr rfl
      intro j hj
      have hc : FullCell (2*m-1) (t-1) j := by
        have := mem_range.mp hj
        unfold FullCell
        omega
      simp only [restoreMagnitude,appendMagnitudeTop,if_pos hc,
        if_pos (by omega : t-1<2*(m-1))]
    rw [he,rowSum_restore h hl]
  · have hm : 0<m := by omega
    have he : t=2*m-1 := by omega
    have hy : rowSum y t=0 := by
      apply sum_eq_zero
      intro j _
      rw [h.padding (t-1) j (by unfold FreeCell; omega),Nat.cast_zero]
    have hx : rowSum (restoreMagnitude m N y) t=(m : ℤ)*N := by
      unfold rowSum
      rw [show (t+1)/2=m by omega]
      have hv' (j : ℕ) (hj : j∈range m) : restoreMagnitude m N y (t-1) j=N := by
        have hr : t-1=2*m-2 := by omega
        rw [hr]
        exact (restoreMagnitude_valid h).top j (mem_range.mp hj)
      calc
        _ = ∑ _j ∈ range m,(N : ℤ) := by
          apply sum_congr rfl
          intro j hj
          rw [hv' j hj]
        _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
    rw [hx,hy,show t-(m-1)=m by omega,add_zero]

def reducedSectorWeight {m : ℕ} (ε : Fin m → Bool) (y : Grid) (i : Fin m) : ℤ :=
  sectorSign ε i*previousSectorSign ε i*
    (rowSum y (2*i.val+1)-2*rowSum y (2*i.val)+rowSum y (2*i.val-1))

/-- The removed constants cancel in every source weight for even m, including its last weight. -/
theorem sectorWeight_restoreMagnitude {q N : ℕ} {y : Grid}
    (h : ReducedPattern (2*q-1) N y) (ε : Fin (2*q) → Bool) (i : Fin (2*q)) :
    sectorWeight ε (restoreMagnitude (2*q) N y) i=reducedSectorWeight ε y i := by
  have ht := i.isLt
  have he (t : ℕ) : unsignedRowSum (restoreMagnitude (2*q) N y) t=
      rowSum (restoreMagnitude (2*q) N y) t := rfl
  unfold sectorWeight reducedSectorWeight
  simp only [he,show 2*(i.val+1)-1=2*i.val+1 by omega,
    show 2*(i.val+1)-2=2*i.val by omega,show 2*(i.val+1)-3=2*i.val-1 by omega]
  rw [rowSum_restoreMagnitude h (by omega),rowSum_restoreMagnitude h (by omega),
    rowSum_restoreMagnitude h (by omega)]
  have ha : (((2*i.val+1-(2*q-1) : ℕ) : ℤ)-
      2*((2*i.val-(2*q-1) : ℕ) : ℤ)+((2*i.val-1-(2*q-1) : ℕ) : ℤ))=0 := by omega
  linear_combination (sectorSign ε i*previousSectorSign ε i)*ha*(N : ℤ)

/-- The final starter was removed with the top row; every other starter has its actual shifted coordinate. -/
def reducedStarter {m : ℕ} (N : ℕ) (y : Grid) (i : Fin m) : ℕ :=
  if i.val+1=m then N else y (2*i.val) (i.val-shift (m-1) (2*i.val))

theorem restoreMagnitude_starter {m N : ℕ} {y : Grid} (i : Fin m) :
    restoreMagnitude m N y (2*i.val) i.val=reducedStarter N y i := by
  have hi := i.isLt
  have hc : FullCell (2*m-1) (2*i.val) i.val := by unfold FullCell; omega
  unfold restoreMagnitude appendMagnitudeTop reducedStarter
  rw [if_pos hc]
  by_cases hl : i.val+1=m
  · rw [if_pos hl,if_neg (by omega)]
  · rw [if_neg hl,if_pos (by omega)]
    have hcs : FullCell (2*(m-1)) (2*i.val) i.val := by unfold FullCell; omega
    rw [restore,if_pos hcs,if_neg (by unfold shift; omega)]

def ReducedSectorSigns {m : ℕ} (N : ℕ) (ε : Fin m → Bool) (y : Grid) : Prop :=
  ∀ i,ε i=true → 0<reducedStarter N y i

def reducedSectorBlock {m : ℕ} (ε : Fin m → Bool) (y : Grid) (a β : ℕ) : ℤ :=
  ∑ t ∈ range β, if h : a+t<m then reducedSectorWeight ε y ⟨a+t,h⟩ else 0

def ReducedSectorBalanced (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (y : Grid) : Prop :=
  ∀ i : Fin k,reducedSectorBlock ε y (2*i.val*β) β=
    reducedSectorBlock ε y ((2*i.val+1)*β) β

end BaileyKeating.Orthogonal
