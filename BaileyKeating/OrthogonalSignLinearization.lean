import BaileyKeating.OrthogonalWeights

/-! # Exact signed-sector weights in unsigned coordinates

Fixing the signs makes the source exponent an integer linear combination
of unsigned row sums. Negative signs require strictly positive starter
magnitudes, preserving the source's convention at zero.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

def unsignedRowSum (x : Grid) (r : ℕ) : ℤ := ∑ j ∈ range ((r+1)/2), (x (r-1) j : ℤ)

theorem rowAbsSum_eq_unsignedRowSum (x : SignedGrid) (r : ℕ) :
    rowAbsSum x r=unsignedRowSum (magnitude x) r := by
  simp only [rowAbsSum,unsignedRowSum,magnitude,Int.natCast_natAbs]

def sectorSign {m : ℕ} (ε : Fin m → Bool) (i : Fin m) : ℤ := if ε i then -1 else 1

def previousSectorSign {m : ℕ} (ε : Fin m → Bool) (i : Fin m) : ℤ :=
  if hi : i.val=0 then 1 else sectorSign ε ⟨i.val-1,by have := i.isLt; omega⟩

def sectorWeight {m : ℕ} (ε : Fin m → Bool) (x : Grid) (i : Fin m) : ℤ :=
  sectorSign ε i*previousSectorSign ε i*
    (unsignedRowSum x (2*(i.val+1)-1)-2*unsignedRowSum x (2*(i.val+1)-2)+
      unsignedRowSum x (2*(i.val+1)-3))

theorem signSector_current {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (p : SignSector N k β ε) (i : Fin (2*(k*β))) :
    sourceSign (starter p.val.val.val (i.val+1))=sectorSign ε i := by
  have he := sourceSign_eq_profile p.val.val i
  rw [congrFun p.property i] at he
  exact he

theorem signSector_previous {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (p : SignSector N k β ε) (i : Fin (2*(k*β))) :
    sourceSign (starter p.val.val.val i.val)=previousSectorSign ε i := by
  by_cases hi : i.val=0
  · rw [previousSectorSign,dif_pos hi,hi,starter_zero,sourceSign_zero]
  · let j : Fin (2*(k*β)) := ⟨i.val-1,by have := i.isLt; omega⟩
    have hj : j.val+1=i.val := by dsimp only [j]; omega
    have he := signSector_current p j
    rw [hj] at he
    simpa only [previousSectorSign,dif_neg hi,j] using he

theorem weight_eq_sectorWeight {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (p : SignSector N k β ε) (i : Fin (2*(k*β))) :
    weight p.val.val.val (i.val+1)=sectorWeight ε (magnitude p.val.val.val) i := by
  rw [weight,Nat.add_sub_cancel,signSector_current p i,signSector_previous p i]
  simp only [rowAbsSum_eq_unsignedRowSum,sectorWeight]

theorem signSector_negative_starter {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (p : SignSector N k β ε) (i : Fin (2*(k*β))) (hi : ε i=true) :
    0 < magnitude p.val.val.val (2*i.val) i.val := by
  have he : decide (starter p.val.val.val (i.val+1) < 0)=true := by
    change signProfile p.val.val i=true
    rw [congrFun p.property i,hi]
  have hn := of_decide_eq_true he
  rw [starter_succ] at hn
  exact Int.natAbs_pos.mpr (ne_of_lt hn)

end BaileyKeating.Orthogonal
