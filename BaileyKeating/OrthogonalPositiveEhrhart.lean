import BaileyKeating.OrthogonalHomogeneousRows
import BaileyKeating.StrictHalfspaceEhrhart
import BaileyKeating.OrthogonalHaarCount

/-! # Positive-rank Ehrhart quasipolynomiality of the original signed count -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace BaileyKeating.Orthogonal
open Finset Ehrhart Polynomiality
variable {k β : ℕ}

theorem weakHomogeneousCone_height_nonneg (ε : Fin (2*(k*β)) → Bool)
    (x : HomogeneousCell k β → ℝ) (hx : x∈weakHomogeneousCone ε) : 0≤x none :=
  ((mem_weakHomogeneousCone ε x).mp hx).1

theorem weakHomogeneousCone_height_zero (ε : Fin (2*(k*β)) → Bool)
    (x : HomogeneousCell k β → ℝ) (hx : x∈weakHomogeneousCone ε) (hz : x none=0) : x=0 := by
  have h := (mem_weakHomogeneousCone ε x).mp hx
  funext d
  cases d with
  | none => exact hz
  | some c =>
    have hl := h.2.1.nonneg c.val.1.val c.val.2.val
    have hu := h.2.1.bound c.val.1.val c.val.2.val
    simp only [extendCellVector_cell,hz] at hl hu
    exact le_antisymm hu hl

theorem weakHomogeneousCone_starter_nonneg (ε : Fin (2*(k*β)) → Bool)
    (x : HomogeneousCell k β → ℝ) (hx : x∈weakHomogeneousCone ε) (i : Fin (2*(k*β))) :
    0 ≤ integerLinearForm (starterRow i) x := by
  have h := (mem_weakHomogeneousCone ε x).mp hx
  rw [starterRow_apply,realReducedStarter]
  split_ifs
  · exact h.1
  · exact h.2.1.nonneg _ _

abbrev NegativeLabel (ε : Fin (2*(k*β)) → Bool) := {i : Fin (2*(k*β)) // ε i=true}

def HomogeneousSectorPoints (ε : Fin (2*(k*β)) → Bool) (N : ℕ) :=
  {z : HomogeneousCell k β → ℤ // z none=(N : ℤ) ∧
    castLatticeVector z∈weakHomogeneousCone ε ∧
    ∀ i : NegativeLabel ε,0 < integerLinearForm (starterRow i.val) (castLatticeVector z)}

def sectorHomogeneousEquiv (ε : Fin (2*(k*β)) → Bool) (N : ℕ) :
    IntegerSectorRegionPoints N k β ε ≃ HomogeneousSectorPoints ε N where
  toFun z := ⟨fun d => d.elim (N : ℤ) z.val,rfl,by
    apply (mem_weakHomogeneousCone ε _).mpr
    exact ⟨Nat.cast_nonneg N,z.property.1,z.property.2.2⟩,by
      intro i
      rw [starterRow_apply]
      exact z.property.2.1 i.val i.property⟩
  invFun z := ⟨fun c => z.val (some c),by
    have h := (mem_weakHomogeneousCone ε _).mp z.property.2.1
    have hheight : (castLatticeVector z.val) none=(N : ℝ) := by
      change (z.val none : ℝ)=(N : ℝ)
      rw [z.property.1,Int.cast_natCast]
    rw [hheight] at h
    refine ⟨h.2.1,?_,h.2.2⟩
    intro i hi
    have hp := z.property.2.2 ⟨i,hi⟩
    rw [starterRow_apply,hheight] at hp
    exact hp⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext d
    cases d with
    | none => exact z.property.1.symm
    | some _ => rfl

theorem homogeneousSectorPoints_quasipolynomial_pos (ε : Fin (2*(k*β)) → Bool) :
    PositiveQuasipolynomial (fun N => (Nat.card (HomogeneousSectorPoints ε N) : ℚ)) := by
  classical
  letI : Fintype (NegativeLabel ε) := Fintype.ofFinite _
  exact strict_halfspaces_quasipolynomial_pos Finset.univ (weakRow ε)
    (fun i : NegativeLabel ε => starterRow i.val) none
    (weakHomogeneousCone_height_nonneg ε) (weakHomogeneousCone_height_zero ε)
    (fun x hx i => weakHomogeneousCone_starter_nonneg ε x hx i.val)

theorem integerSectorRegionPoints_quasipolynomial_pos (ε : Fin (2*(k*β)) → Bool) :
    PositiveQuasipolynomial (fun N => (Nat.card (IntegerSectorRegionPoints N k β ε) : ℚ)) := by
  obtain ⟨h,hh,E,hE⟩ := homogeneousSectorPoints_quasipolynomial_pos ε
  refine ⟨h,hh,E,?_⟩
  intro N hN
  change (Nat.card (IntegerSectorRegionPoints N k β ε) : ℚ)=_
  rw [Nat.card_congr (sectorHomogeneousEquiv ε N)]
  exact hE N hN

theorem gtCount_quasipolynomial_pos (k β : ℕ) :
    PositiveQuasipolynomial (fun N => (Nat.card (GT N k β) : ℚ)) := by
  have hsum := PositiveQuasipolynomial.sum
    (fun ε : Fin (2*(k*β)) → Bool => fun N => (Nat.card (IntegerSectorRegionPoints N k β ε) : ℚ))
    (fun ε => integerSectorRegionPoints_quasipolynomial_pos ε)
  obtain ⟨h,hh,E,hE⟩ := hsum
  refine ⟨h,hh,E,?_⟩
  intro N hN
  have he := hE N hN
  change (Nat.card (GT N k β) : ℚ)=_
  rw [card_gt_eq_sum_signSectors,Nat.cast_sum]
  convert he using 1
  apply Finset.sum_congr rfl
  intro ε _
  rw [Nat.card_congr (signSectorIntegerRegionEquiv N k β ε)]

end BaileyKeating.Orthogonal
