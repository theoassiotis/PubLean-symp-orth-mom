import BaileyKeating.OrthogonalGeneralPatterns
import BaileyKeating.OrthogonalSignLinearization
import BaileyKeating.ReducedPatterns

/-! # Magnitudes and exact sign reconstruction for rectangular orthogonal patterns -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

structure MagnitudePattern (m N : ℕ) (x : Grid) : Prop extends HalfPattern (2*m-1) x where
  top : ∀ j,j<m → x (2*m-2) j=N

theorem magnitudePattern {m N : ℕ} (p : RectangularPatterns m N) :
    MagnitudePattern m N (magnitude p.val) := by
  rcases p.property with h | h
  · exact ⟨h.interlacing,h.magnitude_top⟩
  · exact ⟨h.interlacing,h.magnitude_top⟩

def signedLift {m : ℕ} (ε : Fin m → Bool) (x : Grid) : SignedGrid := fun r j =>
  if h : r=2*j ∧ j<m then sectorSign ε ⟨j,h.2⟩ * (x r j : ℤ) else (x r j : ℤ)

theorem magnitude_signedLift {m : ℕ} (ε : Fin m → Bool) (x : Grid) :
    magnitude (signedLift ε x)=x := by
  funext r j
  unfold magnitude signedLift
  split_ifs with h
  · cases he : ε ⟨j,h.2⟩ <;> simp [sectorSign,he]
  · exact Int.natAbs_natCast _

theorem signedLift_rectangular {m N : ℕ} (ε : Fin m → Bool) {x : Grid}
    (h : MagnitudePattern m N x) :
    RectPattern m N false (signedLift ε x) ∨ RectPattern m N true (signedLift ε x) := by
  apply (topPattern_rectangle_iff m N _).mp
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [magnitude_signedLift]
    exact h.toHalfPattern
  · intro r j hc hr
    simp only [signedLift,hr,false_and,dif_neg (not_false)]
    exact Int.natCast_nonneg _
  · intro j
    rw [magnitude_signedLift]
    exact h.top j.val j.isLt

theorem signProfile_signedLift {m N : ℕ} (ε : Fin m → Bool) {x : Grid}
    (h : MagnitudePattern m N x)
    (hs : ∀ i : Fin m,ε i=true → 0<x (2*i.val) i.val) :
    signProfile ⟨signedLift ε x,signedLift_rectangular ε h⟩=ε := by
  funext i
  change decide (starter (signedLift ε x) (i.val+1)<0)=ε i
  rw [starter_succ]
  have hv : signedLift ε x (2*i.val) i.val=sectorSign ε i*(x (2*i.val) i.val : ℤ) :=
    dif_pos ⟨rfl,i.isLt⟩
  rw [hv]
  cases he : ε i
  · simp only [sectorSign,he,Bool.false_eq_true,if_false,one_mul]
    exact decide_eq_false (not_lt.mpr (Int.natCast_nonneg _))
  · have hp : (0 : ℤ)<x (2*i.val) i.val := by exact_mod_cast hs i he
    simp only [sectorSign,he,if_true,neg_one_mul]
    exact decide_eq_true (neg_neg_of_pos hp)

theorem signedLift_signProfile {m N : ℕ} (p : RectangularPatterns m N) :
    signedLift (signProfile p) (magnitude p.val)=p.val := by
  funext r j
  unfold signedLift
  split_ifs with h
  · have he := sourceSign_eq_profile p ⟨j,h.2⟩
    rw [starter_succ] at he
    change sectorSign (signProfile p) ⟨j,h.2⟩ * ((p.val r j).natAbs : ℤ) = p.val r j
    rw [Int.natCast_natAbs]
    have he' : sectorSign (signProfile p) ⟨j,h.2⟩=sourceSign (p.val r j) := by
      simpa only [sectorSign,h.1] using he.symm
    rw [he']
    exact sourceSign_mul_abs _
  · change ((p.val r j).natAbs : ℤ)=p.val r j
    rw [Int.natCast_natAbs]
    apply abs_of_nonneg
    by_cases hc : FullCell (2*m-1) r j
    · have hr : r ≠ 2*j := by intro he; exact h ⟨he,by obtain ⟨_,_⟩ := hc; omega⟩
      exact p.property.elim (fun hp => hp.nonnegative r j hc hr) (fun hp => hp.nonnegative r j hc hr)
    · rw [rectangular_pattern_padding p r j hc]

theorem profile_negative_magnitude {m N : ℕ} (p : RectangularPatterns m N)
    (i : Fin m) (hi : signProfile p i=true) : 0<magnitude p.val (2*i.val) i.val := by
  have he : decide (p.val (2*i.val) i.val<0)=true := by
    simpa only [signProfile,starter_succ] using hi
  exact Int.natAbs_pos.mpr (ne_of_lt (of_decide_eq_true he))

end BaileyKeating.Orthogonal
