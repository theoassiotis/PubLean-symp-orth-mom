import BaileyKeating.SymmetryPointDegree
import BaileyKeating.ReducedRegionLattice
import BaileyKeating.SourceInteriorPoint
import BaileyKeating.ConvexBoundedLatticeEstimate

/-! # The paper's two joined half-patterns at the symmetry point

No balance equations are imposed. The original reduced coordinates are
ordinary product Lebesgue coordinates, of dimension s(s+1)/2.
-/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Finset Set MeasureTheory
open scoped Pointwise

def region (s : ℕ) (L : ℝ) : Set (CellVector s ℝ) :=
  {v | RealReducedPattern s L (extendCellVector v)}

theorem region_subset_cube (s : ℕ) (L : ℝ) : region s L⊆Set.Icc 0 (fun _ => L) := by
  intro v hv
  exact ⟨fun c => by simpa only [extendCellVector_cell] using hv.nonneg c.val.1.val c.val.2.val,
    fun c => by simpa only [extendCellVector_cell] using hv.bound c.val.1.val c.val.2.val⟩

theorem convex_region (s : ℕ) (L : ℝ) : Convex ℝ (region s L) := by
  intro v hv w hw a b ha hb hab
  change RealReducedPattern s L (extendCellVector (a • v+b • w))
  rw [extendCellVector_linear]
  exact hv.convex_combination hw a b ha hb hab

theorem region_dilate_pos (s : ℕ) (a : ℝ) (ha : 0<a) :
    region s a=(a • region s 1) := by
  ext v
  constructor
  · intro hv
    refine ⟨a⁻¹ • v,?_,?_⟩
    · change RealReducedPattern s 1 (extendCellVector (a⁻¹ • v))
      rw [extendCellVector_smul]
      simpa only [inv_mul_cancel₀ ha.ne'] using hv.smul a⁻¹ (inv_pos.mpr ha).le
    · change a • (a⁻¹ • v)=v
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  · rintro ⟨u,hu,rfl⟩
    change RealReducedPattern s a (extendCellVector (a • u))
    rw [extendCellVector_smul]
    simpa only [mul_one] using hu.smul a ha.le

abbrev IntegerPoints (N s : ℕ) := {z : CellVector s ℤ // (fun c => (z c : ℝ))∈region s N}
abbrev NaturalPoints (N s : ℕ) := {v : CellVector s ℕ // ReducedPattern s N (extendCellVector v)}

def reducedNaturalEquiv (N s : ℕ) : {y : Grid // ReducedPattern s N y} ≃ NaturalPoints N s where
  toFun y := ⟨cellCoordinates y.val,by rw [extend_cellCoordinates y.val y.property.padding]; exact y.property⟩
  invFun v := ⟨extendCellVector v.val,v.property⟩
  left_inv y := Subtype.ext (extend_cellCoordinates y.val y.property.padding)
  right_inv v := Subtype.ext (cellCoordinates_extend v.val)

theorem natPoint_mem_iff (N s : ℕ) (v : CellVector s ℕ) :
    (fun c => (v c : ℝ))∈region s N ↔ ReducedPattern s N (extendCellVector v) := by
  change RealReducedPattern s N (extendCellVector (fun c => (v c : ℝ))) ↔ _
  rw [← realCastGrid_extend,realReducedPattern_cast_iff]

theorem integerPoint_nonneg {N s : ℕ} (z : IntegerPoints N s) (c : ReducedCell s) : 0≤z.val c := by
  have h := z.property.nonneg c.val.1.val c.val.2.val
  rw [extendCellVector_cell] at h
  exact_mod_cast h

def naturalIntegerEquiv (N s : ℕ) : NaturalPoints N s ≃ IntegerPoints N s where
  toFun v := ⟨fun c => (v.val c : ℤ),by
    simpa only [Int.cast_natCast] using (natPoint_mem_iff N s v.val).mpr v.property⟩
  invFun z := ⟨fun c => (z.val c).toNat,by
    apply (natPoint_mem_iff N s _).mp
    have he : (fun c => ((z.val c).toNat : ℝ))=(fun c => (z.val c : ℝ)) := by
      funext c
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (integerPoint_nonneg z c)]
    rw [he]
    exact z.property⟩
  left_inv v := by apply Subtype.ext; funext c; exact Int.toNat_natCast _
  right_inv z := by apply Subtype.ext; funext c; exact Int.toNat_of_nonneg (integerPoint_nonneg z c)

def rectangularIntegerEquiv (N s : ℕ) : TypeC.Pattern (TypeC.rectangleSignature s N) ≃ IntegerPoints N s :=
  ((TypeC.rectangularPatternEquiv s N).trans (rectReducedEquiv s N)).trans
    ((reducedNaturalEquiv N s).trans (naturalIntegerEquiv N s))

theorem moment_eq_integerPoints (N s : ℕ) : moment N s=(Nat.card (IntegerPoints N s) : ℝ) := by
  rw [moment_eq_count,Nat.card_congr (rectangularIntegerEquiv N s)]

def regionVolume (s : ℕ) : ℝ := (volume (region s 1)).toReal

theorem moment_volume_error_bound (s : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∃ N₀ : ℕ,∀ N : ℕ,N₀≤N →
      |moment N s-regionVolume s*(N : ℝ)^rootDegree s|≤B*(N : ℝ)^(rootDegree s-1) := by
  obtain ⟨B,hB,N₀,h⟩ := convex_unitCube_lattice_count_error (convex_region s 1) (region_subset_cube s 1)
  refine ⟨B,hB,max N₀ 1,?_⟩
  intro N hN
  have hh := h N (by omega)
  rw [card_reducedCell_general] at hh
  have he : (Nat.card (UnitCubeLatticePoints (region s 1) N))=Nat.card (IntegerPoints N s) := by
    unfold UnitCubeLatticePoints IntegerPoints
    rw [← region_dilate_pos s (N : ℝ) (by exact_mod_cast (by omega : 0<N))]
  rw [he,← moment_eq_integerPoints] at hh
  simpa only [regionVolume,mul_comm (volume (region s 1)).toReal] using hh

end BaileyKeating.SymmetryPoint
