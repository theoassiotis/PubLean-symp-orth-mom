import BaileyKeating.OrthogonalRealReducedRegion
import BaileyKeating.OrthogonalReducedCellCardinality
import BaileyKeating.ReducedRegionLattice

/-! # Actual SO moments as sums of exact integer points of the sign-sector regions -/
noncomputable section
namespace BaileyKeating.Orthogonal

theorem natVector_mem_realReducedSectorRegion_iff (N k β : ℕ)
    (ε : Fin (2*(k*β)) → Bool) (v : CellVector (2*(k*β)-1) ℕ) :
    (fun c => (v c : ℝ)) ∈ realReducedSectorRegion k β ε N ↔
      ReducedPattern (2*(k*β)-1) N (extendCellVector v) ∧
        ReducedSectorSigns N ε (extendCellVector v) ∧
        ReducedSectorBalanced k β ε (extendCellVector v) := by
  change (RealReducedPattern _ _ (extendCellVector (fun c => (v c : ℝ))) ∧
    RealReducedSectorSigns _ _ (extendCellVector (fun c => (v c : ℝ))) ∧
    RealReducedSectorBalanced _ _ _ (extendCellVector (fun c => (v c : ℝ)))) ↔ _
  rw [← realCastGrid_extend,realReducedPattern_cast_iff,
    realReducedSectorSigns_cast_iff,realReducedSectorBalanced_cast_iff]

abbrev NatSectorRegionPoints (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :=
  {v : CellVector (2*(k*β)-1) ℕ // (fun c => (v c : ℝ)) ∈ realReducedSectorRegion k β ε N}

abbrev IntegerSectorRegionPoints (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :=
  {z : CellVector (2*(k*β)-1) ℤ // (fun c => (z c : ℝ)) ∈ realReducedSectorRegion k β ε N}

def reducedNatSectorRegionEquiv (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    ReducedSector N k β ε ≃ NatSectorRegionPoints N k β ε where
  toFun y := ⟨cellCoordinates y.val,by
    apply (natVector_mem_realReducedSectorRegion_iff N k β ε _).mpr
    rw [extend_cellCoordinates y.val y.property.1.padding]
    exact y.property⟩
  invFun v := ⟨extendCellVector v.val,
    (natVector_mem_realReducedSectorRegion_iff N k β ε v.val).mp v.property⟩
  left_inv y := Subtype.ext (extend_cellCoordinates y.val y.property.1.padding)
  right_inv v := Subtype.ext (cellCoordinates_extend v.val)

theorem integerSectorRegionPoint_nonneg {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (z : IntegerSectorRegionPoints N k β ε) (c : ReducedCell (2*(k*β)-1)) : 0≤z.val c := by
  have h := z.property.1.nonneg c.val.1.val c.val.2.val
  rw [extendCellVector_cell] at h
  exact_mod_cast h

def natIntegerSectorRegionEquiv (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    NatSectorRegionPoints N k β ε ≃ IntegerSectorRegionPoints N k β ε where
  toFun v := ⟨fun c => (v.val c : ℤ),by simpa only [Int.cast_natCast] using v.property⟩
  invFun z := ⟨fun c => (z.val c).toNat,by
    have hc : (fun c => ((z.val c).toNat : ℝ))=fun c => (z.val c : ℝ) := by
      funext c
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (integerSectorRegionPoint_nonneg z c)]
    rw [hc]
    exact z.property⟩
  left_inv v := by
    apply Subtype.ext
    funext c
    exact Int.toNat_natCast _
  right_inv z := by
    apply Subtype.ext
    funext c
    exact Int.toNat_of_nonneg (integerSectorRegionPoint_nonneg z c)

def signSectorIntegerRegionEquiv (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    SignSector N k β ε ≃ IntegerSectorRegionPoints N k β ε :=
  ((signSectorReducedEquiv N k β ε).trans (reducedNatSectorRegionEquiv N k β ε)).trans
    (natIntegerSectorRegionEquiv N k β ε)

instance integerSectorRegionPoints_finite (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    Finite (IntegerSectorRegionPoints N k β ε) :=
  Finite.of_equiv (SignSector N k β ε) (signSectorIntegerRegionEquiv N k β ε)

/-- Proposition 5.3 on all reduced coordinates, with the sign labels retained. -/
theorem momentSO_eq_sum_integerSectorRegionPoints (N k β : ℕ) :
    Analytic.momentSO N k β=∑ ε : Fin (2*(k*β)) → Bool,
      (Nat.card (IntegerSectorRegionPoints N k β ε) : ℝ) := by
  rw [Analytic.momentSO_eq_sum_signSector_counts]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Nat.card_congr (signSectorIntegerRegionEquiv N k β ε)]
end BaileyKeating.Orthogonal
