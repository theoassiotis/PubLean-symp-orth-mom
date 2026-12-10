import BaileyKeating.OrthogonalReducedArrays
import BaileyKeating.RealReducedRegion

/-! # Exact convex real regions for the sign-labelled reduced orthogonal arrays

The k homogeneous balance equations are retained on all reduced coordinates.
Negative starter signs give strict facets, so these regions need not be closed.
The removed top starter is included in the sign condition as the constant L.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset Set

def realReducedSectorWeight {m : ℕ} (ε : Fin m → Bool) (x : RealGrid) (i : Fin m) : ℝ :=
  (sectorSign ε i : ℝ)*(previousSectorSign ε i : ℝ)*
    (realRowSum x (2*i.val+1)-2*realRowSum x (2*i.val)+realRowSum x (2*i.val-1))

def realReducedSectorBlock {m : ℕ} (ε : Fin m → Bool) (x : RealGrid) (a β : ℕ) : ℝ :=
  ∑ t ∈ range β,if h : a+t<m then realReducedSectorWeight ε x ⟨a+t,h⟩ else 0

def RealReducedSectorBalanced (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (x : RealGrid) : Prop :=
  ∀ i : Fin k,realReducedSectorBlock ε x (2*i.val*β) β=
    realReducedSectorBlock ε x ((2*i.val+1)*β) β

def realReducedStarter {m : ℕ} (L : ℝ) (x : RealGrid) (i : Fin m) : ℝ :=
  if i.val+1=m then L else x (2*i.val) (i.val-shift (m-1) (2*i.val))

def RealReducedSectorSigns {m : ℕ} (L : ℝ) (ε : Fin m → Bool) (x : RealGrid) : Prop :=
  ∀ i,ε i=true → 0<realReducedStarter L x i

@[simp] theorem realReducedSectorWeight_cast {m : ℕ} (ε : Fin m → Bool) (y : Grid) (i : Fin m) :
    realReducedSectorWeight ε (realCastGrid y) i=(reducedSectorWeight ε y i : ℝ) := by
  simp only [realReducedSectorWeight,reducedSectorWeight,realRowSum_cast,
    Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat]

@[simp] theorem realReducedSectorBlock_cast {m : ℕ} (ε : Fin m → Bool) (y : Grid) (a β : ℕ) :
    realReducedSectorBlock ε (realCastGrid y) a β=(reducedSectorBlock ε y a β : ℝ) := by
  simp only [realReducedSectorBlock,reducedSectorBlock,Int.cast_sum]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp only [realReducedSectorWeight_cast,Int.cast_zero]

theorem realReducedSectorBalanced_cast_iff (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (y : Grid) :
    RealReducedSectorBalanced k β ε (realCastGrid y) ↔ ReducedSectorBalanced k β ε y := by
  simp only [RealReducedSectorBalanced,ReducedSectorBalanced,realReducedSectorBlock_cast,Int.cast_inj]

@[simp] theorem realReducedStarter_cast {m : ℕ} (N : ℕ) (y : Grid) (i : Fin m) :
    realReducedStarter (N : ℝ) (realCastGrid y) i=(reducedStarter N y i : ℝ) := by
  unfold realReducedStarter reducedStarter
  split_ifs <;> rfl

theorem realReducedSectorSigns_cast_iff {m : ℕ} (N : ℕ) (ε : Fin m → Bool) (y : Grid) :
    RealReducedSectorSigns (N : ℝ) ε (realCastGrid y) ↔ ReducedSectorSigns N ε y := by
  simp only [RealReducedSectorSigns,ReducedSectorSigns,realReducedStarter_cast,Nat.cast_pos]

theorem realReducedSectorWeight_linear {m : ℕ} (ε : Fin m → Bool) (x y : RealGrid)
    (a b : ℝ) (i : Fin m) :
    realReducedSectorWeight ε (a • x+b • y) i=
      a*realReducedSectorWeight ε x i+b*realReducedSectorWeight ε y i := by
  simp only [realReducedSectorWeight,realRowSum_linear]
  ring

theorem realReducedSectorBlock_linear {m : ℕ} (ε : Fin m → Bool) (x y : RealGrid)
    (a b : ℝ) (s β : ℕ) :
    realReducedSectorBlock ε (a • x+b • y) s β=
      a*realReducedSectorBlock ε x s β+b*realReducedSectorBlock ε y s β := by
  simp only [realReducedSectorBlock,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp only [realReducedSectorWeight_linear,mul_zero,add_zero]

theorem RealReducedSectorBalanced.linear {k β : ℕ} {ε : Fin (2*(k*β)) → Bool} {x y : RealGrid}
    (hx : RealReducedSectorBalanced k β ε x) (hy : RealReducedSectorBalanced k β ε y) (a b : ℝ) :
    RealReducedSectorBalanced k β ε (a • x+b • y) := by
  intro i
  rw [realReducedSectorBlock_linear,realReducedSectorBlock_linear,hx i,hy i]

theorem realReducedStarter_convex {m : ℕ} (L : ℝ) (x y : RealGrid) (a b : ℝ)
    (hab : a+b=1) (i : Fin m) :
    realReducedStarter L (a • x+b • y) i=
      a*realReducedStarter L x i+b*realReducedStarter L y i := by
  unfold realReducedStarter
  split_ifs
  · rw [← add_mul,hab,one_mul]
  · rfl

theorem RealReducedSectorSigns.convex_combination {m : ℕ} {L : ℝ} {ε : Fin m → Bool} {x y : RealGrid}
    (hx : RealReducedSectorSigns L ε x) (hy : RealReducedSectorSigns L ε y)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    RealReducedSectorSigns L ε (a • x+b • y) := by
  intro i hi
  rw [realReducedStarter_convex L x y a b hab]
  have hx' := hx i hi
  have hy' := hy i hi
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    simpa only [ha0,hb1,zero_mul,one_mul,zero_add] using hy'
  · have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)

def realReducedSectorRegion (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (L : ℝ) :
    Set (CellVector (2*(k*β)-1) ℝ) :=
  {v | RealReducedPattern (2*(k*β)-1) L (extendCellVector v) ∧
    RealReducedSectorSigns L ε (extendCellVector v) ∧
    RealReducedSectorBalanced k β ε (extendCellVector v)}

theorem convex_realReducedSectorRegion (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (L : ℝ) :
    Convex ℝ (realReducedSectorRegion k β ε L) := by
  intro v hv w hw a b ha hb hab
  change RealReducedPattern _ L (extendCellVector (a • v+b • w)) ∧ _
  rw [extendCellVector_linear]
  exact ⟨hv.1.convex_combination hw.1 a b ha hb hab,
    hv.2.1.convex_combination hw.2.1 a b ha hb hab,hv.2.2.linear hw.2.2 a b⟩

theorem realReducedSectorRegion_subset_cube (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (L : ℝ) :
    realReducedSectorRegion k β ε L ⊆ Set.Icc 0 (fun _ => L) := by
  intro v hv
  constructor
  · intro c
    simpa only [extendCellVector_cell] using hv.1.nonneg c.val.1.val c.val.2.val
  · intro c
    simpa only [extendCellVector_cell] using hv.1.bound c.val.1.val c.val.2.val

theorem realReducedSectorRegion_isBounded (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (L : ℝ) :
    Bornology.IsBounded (realReducedSectorRegion k β ε L) :=
  (isCompact_Icc : IsCompact (Set.Icc (0 : CellVector (2*(k*β)-1) ℝ) (fun _ => L))).isBounded.subset
    (realReducedSectorRegion_subset_cube k β ε L)

/-- At scale zero every unsigned coordinate is zero. -/
theorem realReducedSectorRegion_zero_vector {k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    {v : CellVector (2*(k*β)-1) ℝ} (hv : v∈realReducedSectorRegion k β ε 0) : v=0 := by
  funext c
  have h := realReducedSectorRegion_subset_cube k β ε 0 hv
  exact le_antisymm (h.2 c) (h.1 c)

/-- No negative label survives at scale zero, including the removed top starter. -/
theorem realReducedSectorRegion_zero_profile {k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    {v : CellVector (2*(k*β)-1) ℝ} (hv : v∈realReducedSectorRegion k β ε 0) : ε=fun _ => false := by
  have he := realReducedSectorRegion_zero_vector hv
  funext i
  cases hi : ε i
  · rfl
  · have hp := hv.2.1 i hi
    rw [he] at hp
    simp [realReducedStarter,extendCellVector_zero] at hp

end BaileyKeating.Orthogonal
