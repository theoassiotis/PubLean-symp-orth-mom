import BaileyKeating.OrthogonalReducedRegionLattice

/-! # Positive dilation of the exact sign-sector regions

Strict negative-starter facets require positive scaling. Rank zero is kept
separate, rather than deduced by scaling a nonempty negatively labelled sector.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Set

theorem realReducedSectorBlock_smul {m : ℕ} (ε : Fin m → Bool) (x : RealGrid)
    (a : ℝ) (s β : ℕ) :
    realReducedSectorBlock ε (a • x) s β=a*realReducedSectorBlock ε x s β := by
  simpa only [zero_smul,add_zero,zero_mul] using realReducedSectorBlock_linear ε x x a 0 s β

theorem RealReducedSectorBalanced.smul {k β : ℕ} {ε : Fin (2*(k*β)) → Bool} {x : RealGrid}
    (hx : RealReducedSectorBalanced k β ε x) (a : ℝ) :
    RealReducedSectorBalanced k β ε (a • x) := by
  intro i
  rw [realReducedSectorBlock_smul,realReducedSectorBlock_smul,hx i]

theorem realReducedStarter_smul {m : ℕ} (L : ℝ) (x : RealGrid) (a : ℝ) (i : Fin m) :
    realReducedStarter (a*L) (a • x) i=a*realReducedStarter L x i := by
  unfold realReducedStarter
  split_ifs <;> rfl

theorem RealReducedSectorSigns.smul {m : ℕ} {L : ℝ} {ε : Fin m → Bool} {x : RealGrid}
    (hx : RealReducedSectorSigns L ε x) (a : ℝ) (ha : 0<a) :
    RealReducedSectorSigns (a*L) ε (a • x) := by
  intro i hi
  rw [realReducedStarter_smul]
  exact mul_pos ha (hx i hi)

theorem mem_realReducedSectorRegion_smul {k β : ℕ} {ε : Fin (2*(k*β)) → Bool} {L : ℝ}
    {v : CellVector (2*(k*β)-1) ℝ} (hv : v∈realReducedSectorRegion k β ε L)
    (a : ℝ) (ha : 0<a) : a • v∈realReducedSectorRegion k β ε (a*L) := by
  have he : extendCellVector (a • v)=a • extendCellVector v := by
    simpa only [zero_smul,add_zero] using extendCellVector_linear a 0 v v
  change RealReducedPattern _ _ (extendCellVector (a • v)) ∧ _
  rw [he]
  exact ⟨hv.1.smul a ha.le,hv.2.1.smul a ha,hv.2.2.smul a⟩

/-- Exact equality with the positive dilate of the unit region, on all reduced coordinates. -/
theorem realReducedSectorRegion_pos_dilate (k β : ℕ) (ε : Fin (2*(k*β)) → Bool)
    (a : ℝ) (ha : 0<a) :
    realReducedSectorRegion k β ε a=(fun v => a • v) '' realReducedSectorRegion k β ε 1 := by
  ext v
  constructor
  · intro hv
    refine ⟨a⁻¹ • v,?_,?_⟩
    · have h := mem_realReducedSectorRegion_smul hv a⁻¹ (inv_pos.mpr ha)
      simpa only [inv_mul_cancel₀ ha.ne',one_mul] using h
    · change a • (a⁻¹ • v)=v
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · rintro ⟨w,hw,rfl⟩
    simpa only [mul_one] using mem_realReducedSectorRegion_smul hw a ha

abbrev IntegerDilatedSectorRegionPoints (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :=
  {z : CellVector (2*(k*β)-1) ℤ // (fun c => (z c : ℝ))∈
    (fun v => (N : ℝ) • v) '' realReducedSectorRegion k β ε 1}

def integerSectorRegionDilatedEquiv (N k β : ℕ) (hN : 0<N) (ε : Fin (2*(k*β)) → Bool) :
    IntegerSectorRegionPoints N k β ε ≃ IntegerDilatedSectorRegionPoints N k β ε :=
  (Equiv.refl _).subtypeEquiv (fun z => by
    rw [realReducedSectorRegion_pos_dilate k β ε N (by exact_mod_cast hN)]
    rfl)

/-- The actual positive-rank moment as the sum of lattice counts in dilated convex sign sectors. -/
theorem momentSO_eq_sum_integerDilatedSectorRegionPoints (N k β : ℕ) (hN : 0<N) :
    Analytic.momentSO N k β=∑ ε : Fin (2*(k*β)) → Bool,
      (Nat.card (IntegerDilatedSectorRegionPoints N k β ε) : ℝ) := by
  rw [momentSO_eq_sum_integerSectorRegionPoints]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Nat.card_congr (integerSectorRegionDilatedEquiv N k β hN ε)]
end BaileyKeating.Orthogonal
