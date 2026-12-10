import BaileyKeating.OrthogonalFreeRegion

/-! # Exact standard-lattice counts after eliminating every balance variable -/
noncomputable section
namespace BaileyKeating.Orthogonal
variable {k β : ℕ}

theorem ringSectorBalanced_intCast_iff (ε : Fin (2*(k*β)) → Bool)
    (v : CellVector (2*(k*β)-1) ℤ) :
    RingSectorBalanced k β ε (extendCellVector (fun c => (v c : ℝ))) ↔
      RingSectorBalanced k β ε (extendCellVector v) := by
  constructor
  · intro h i
    have hh : cellSectorBalance ℝ ε i.val (fun c => (v c : ℝ))=0 := by
      simpa only [cellSectorBalance_apply] using h i
    rw [cellSectorBalance_intCast] at hh
    have hz : cellSectorBalance ℤ ε i.val v=0 := by exact_mod_cast hh
    simpa only [cellSectorBalance_apply] using hz
  · intro h i
    have hh : cellSectorBalance ℤ ε i.val v=0 := by
      simpa only [cellSectorBalance_apply] using h i
    have hz : cellSectorBalance ℝ ε i.val (fun c => (v c : ℝ))=0 := by
      rw [cellSectorBalance_intCast,hh,Int.cast_zero]
    simpa only [cellSectorBalance_apply] using hz

abbrev IntegerFreeRegionPoints (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :=
  {z : BalanceFreeCell k β → ℤ // (fun c => (z c : ℝ))∈freeRealRegion ε hk hβ hq N}

def integerFreeRegionEquiv (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :
    IntegerSectorRegionPoints N k β ε ≃ IntegerFreeRegionPoints ε hk hβ hq N where
  toFun v := ⟨sourceRestrict v.val,by
    have hb : RingSectorBalanced k β ε (extendCellVector v.val) :=
      (ringSectorBalanced_intCast_iff ε v.val).mp
        ((ringSectorBalanced_real_iff k β ε _).mpr v.property.2.2)
    have hm := balanceReconstruct_map (R := ℤ) (S := ℝ) ε hk hβ hq (Int.castRingHom ℝ)
      (sourceRestrict v.val)
    rw [balanceReconstruct_restrict ε hk hβ hq v.val hb] at hm
    simp only [Int.coe_castRingHom] at hm
    change balanceReconstruct ε hk hβ hq (fun c => ((sourceRestrict v.val c : ℤ) : ℝ))∈
      realReducedSectorRegion k β ε N
    rw [hm]
    exact v.property⟩
  invFun u := ⟨balanceReconstruct ε hk hβ hq u.val,by
    have hm := balanceReconstruct_map (R := ℤ) (S := ℝ) ε hk hβ hq (Int.castRingHom ℝ) u.val
    simp only [Int.coe_castRingHom] at hm
    have hu := u.property
    change balanceReconstruct ε hk hβ hq (fun c => (u.val c : ℝ))∈realReducedSectorRegion k β ε N at hu
    rw [hm] at hu
    exact hu⟩
  left_inv v := Subtype.ext (balanceReconstruct_restrict ε hk hβ hq v.val
    ((ringSectorBalanced_intCast_iff ε v.val).mp
      ((ringSectorBalanced_real_iff k β ε _).mpr v.property.2.2)))
  right_inv u := Subtype.ext (sourceRestrict_balanceReconstruct ε hk hβ hq u.val)

def signSectorFreeRegionEquiv (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :
    SignSector N k β ε ≃ IntegerFreeRegionPoints ε hk hβ hq N :=
  (signSectorIntegerRegionEquiv N k β ε).trans (integerFreeRegionEquiv ε hk hβ hq N)

instance integerFreeRegionPoints_finite (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :
    Finite (IntegerFreeRegionPoints ε hk hβ hq N) :=
  Finite.of_equiv (SignSector N k β ε) (signSectorFreeRegionEquiv ε hk hβ hq N)

/-- The actual moment uses genuine Z^d points in the corrected d-dimensional coordinates. -/
theorem momentSO_eq_sum_integerFreeRegionPoints (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :
    Analytic.momentSO N k β=∑ ε : Fin (2*(k*β)) → Bool,
      (Nat.card (IntegerFreeRegionPoints ε hk hβ hq N) : ℝ) := by
  rw [Analytic.momentSO_eq_sum_signSector_counts]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Nat.card_congr (signSectorFreeRegionEquiv ε hk hβ hq N)]

abbrev IntegerDilatedFreeRegionPoints (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) :=
  {z : BalanceFreeCell k β → ℤ // (fun c => (z c : ℝ))∈
    (fun u => (N : ℝ) • u) '' freeRealRegion ε hk hβ hq 1}

def integerFreeRegionDilatedEquiv (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (N : ℕ) (hN : 0<N) :
    IntegerFreeRegionPoints ε hk hβ hq N ≃ IntegerDilatedFreeRegionPoints ε hk hβ hq N :=
  (Equiv.refl _).subtypeEquiv (fun z => by
    rw [freeRealRegion_pos_dilate ε hk hβ hq N (by exact_mod_cast hN)]
    rfl)

theorem momentSO_eq_sum_integerDilatedFreeRegionPoints (hk : 0<k) (hβ : 0<β)
    (hq : 2≤k*β) (N : ℕ) (hN : 0<N) :
    Analytic.momentSO N k β=∑ ε : Fin (2*(k*β)) → Bool,
      (Nat.card (IntegerDilatedFreeRegionPoints ε hk hβ hq N) : ℝ) := by
  rw [momentSO_eq_sum_integerFreeRegionPoints hk hβ hq N]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Nat.card_congr (integerFreeRegionDilatedEquiv ε hk hβ hq N hN)]
end BaileyKeating.Orthogonal
