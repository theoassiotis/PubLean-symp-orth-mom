import BaileyKeating.OrthogonalUnsignedPatterns
import BaileyKeating.RowWeights

/-! # Removing the forced triangle of an orthogonal magnitude pattern

Dropping the final row leaves an ordinary rectangular half-pattern of width
m-1. The existing reduced-diamond relabelling therefore gives exactly the
source's 2m-3 unsigned rows, with shift r+2-m.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

theorem MagnitudePattern.bound {m N : ℕ} {x : Grid} (h : MagnitudePattern m N x)
    (r j : ℕ) : x r j ≤ N := by
  by_cases hc : FullCell (2*m-1) r j
  · have aux : ∀ d r j,r+d+1=2*m-1 → 2*j≤r → x r j≤N := by
      intro d
      induction d with
      | zero => intro r j he hj; rw [show r=2*m-2 by omega,h.top j (by omega)]
      | succ d ih =>
        intro r j he hj
        exact (h.up r j (by omega) hj).trans (ih (r+1) j (by omega) (by omega))
    exact aux (2*m-1-r-1) r j (by obtain ⟨_,_⟩ := hc; omega) hc.2
  · rw [h.padding r j hc]
    exact Nat.zero_le N

theorem MagnitudePattern.forced {m N : ℕ} {x : Grid} (h : MagnitudePattern m N x)
    {r j : ℕ} (hr : r<2*m-1) (hj : 2*j≤r) (hf : j<r+2-m) : x r j=N := by
  have aux : ∀ d r j,r+d+1=2*m-1 → 2*j≤r → j<r+2-m → x r j=N := by
    intro d
    induction d with
    | zero => intro r j he hj hf; exact (show r=2*m-2 by omega) ▸ h.top j (by omega)
    | succ d ih =>
      intro r j he hj hf
      have hn := ih (r+1) (j+1) (by omega) (by omega) (by omega)
      have hd := h.down r j (by omega) (by omega)
      have hu := h.bound r j
      omega
  exact aux (2*m-1-r-1) r j (by omega) hj hf

def dropMagnitudeTop (m : ℕ) (x : Grid) : Grid := fun r j =>
  if r<2*(m-1) then x r j else 0

def appendMagnitudeTop (m N : ℕ) (x : Grid) : Grid := fun r j =>
  if FullCell (2*m-1) r j then if r<2*(m-1) then x r j else N else 0

theorem dropMagnitudeTop_valid {m N : ℕ} {x : Grid} (h : MagnitudePattern m N x) :
    BaileyKeating.RectPattern (m-1) N (dropMagnitudeTop m x) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro r j hc
    by_cases hr : r<2*(m-1)
    · rw [dropMagnitudeTop,if_pos hr,h.padding r j (by unfold FullCell at *; omega)]
    · exact if_neg hr
  · intro r j hr hj
    simp only [dropMagnitudeTop,if_pos hr,if_pos (by omega : r<2*(m-1))]
    exact h.up r j (by omega) hj
  · intro r j hr hj
    simp only [dropMagnitudeTop,if_pos hr,if_pos (by omega : r<2*(m-1))]
    exact h.down r j (by omega) hj
  · intro j hj
    have hm : 0<m-1 := by omega
    rw [dropMagnitudeTop,if_pos (by omega)]
    apply h.forced (by omega) (by omega) (by omega)

theorem appendMagnitudeTop_valid {m N : ℕ} {x : Grid}
    (h : BaileyKeating.RectPattern (m-1) N x) :
    MagnitudePattern m N (appendMagnitudeTop m N x) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro r j hc
    exact if_neg hc
  · intro r j hr hj
    have hc : FullCell (2*m-1) r j := ⟨by omega,hj⟩
    have hn : FullCell (2*m-1) (r+1) j := ⟨hr,by omega⟩
    simp only [appendMagnitudeTop,if_pos hc,if_pos hn]
    by_cases hh : r+1<2*(m-1)
    · rw [if_pos hh,if_pos (by omega)]
      exact h.up r j hh hj
    · rw [if_neg hh]
      by_cases he : r<2*(m-1)
      · rw [if_pos he]
        exact h.le_top he hj
      · rw [if_neg he]
  · intro r j hr hj
    have hc : FullCell (2*m-1) r j := ⟨by omega,by omega⟩
    have hn : FullCell (2*m-1) (r+1) (j+1) := ⟨hr,hj⟩
    simp only [appendMagnitudeTop,if_pos hc,if_pos hn]
    by_cases hh : r+1<2*(m-1)
    · rw [if_pos hh,if_pos (by omega)]
      exact h.down r j hh hj
    · rw [if_neg hh]
      by_cases he : r<2*(m-1)
      · rw [if_pos he,show r=2*(m-1)-1 by omega,h.top j (by omega)]
      · rw [if_neg he]
  · intro j hj
    simp only [appendMagnitudeTop,if_pos (show FullCell (2*m-1) (2*m-2) j by
      unfold FullCell; omega),if_neg (by omega : ¬2*m-2<2*(m-1))]

theorem append_dropMagnitudeTop {m N : ℕ} {x : Grid} (h : MagnitudePattern m N x) :
    appendMagnitudeTop m N (dropMagnitudeTop m x)=x := by
  funext r j
  by_cases hc : FullCell (2*m-1) r j
  · rw [appendMagnitudeTop,if_pos hc]
    by_cases hr : r<2*(m-1)
    · rw [if_pos hr,dropMagnitudeTop,if_pos hr]
    · rw [if_neg hr,show r=2*m-2 by obtain ⟨_,_⟩ := hc; omega,h.top j (by obtain ⟨_,_⟩ := hc; omega)]
  · rw [appendMagnitudeTop,if_neg hc,h.padding r j hc]

theorem drop_appendMagnitudeTop {m N : ℕ} {x : Grid}
    (h : BaileyKeating.RectPattern (m-1) N x) :
    dropMagnitudeTop m (appendMagnitudeTop m N x)=x := by
  funext r j
  by_cases hr : r<2*(m-1)
  · rw [dropMagnitudeTop,if_pos hr]
    by_cases hc : FullCell (2*m-1) r j
    · rw [appendMagnitudeTop,if_pos hc,if_pos hr]
    · rw [appendMagnitudeTop,if_neg hc,h.padding r j (by unfold FullCell at *; omega)]
  · rw [dropMagnitudeTop,if_neg hr,h.padding r j (by unfold FullCell; omega)]

def magnitudeRectEquiv (m N : ℕ) :
    {x : Grid // MagnitudePattern m N x} ≃
      {x : Grid // BaileyKeating.RectPattern (m-1) N x} where
  toFun x := ⟨dropMagnitudeTop m x.val,dropMagnitudeTop_valid x.property⟩
  invFun x := ⟨appendMagnitudeTop m N x.val,appendMagnitudeTop_valid x.property⟩
  left_inv x := Subtype.ext (append_dropMagnitudeTop x.property)
  right_inv x := Subtype.ext (drop_appendMagnitudeTop x.property)

def magnitudeReducedEquiv (m N : ℕ) :
    {x : Grid // MagnitudePattern m N x} ≃ {y : Grid // ReducedPattern (m-1) N y} :=
  (magnitudeRectEquiv m N).trans (rectReducedEquiv (m-1) N)

def restoreMagnitude (m N : ℕ) (y : Grid) : Grid :=
  appendMagnitudeTop m N (restore (m-1) N y)

theorem restoreMagnitude_valid {m N : ℕ} {y : Grid} (h : ReducedPattern (m-1) N y) :
    MagnitudePattern m N (restoreMagnitude m N y) :=
  appendMagnitudeTop_valid (restore_valid h)

end BaileyKeating.Orthogonal
