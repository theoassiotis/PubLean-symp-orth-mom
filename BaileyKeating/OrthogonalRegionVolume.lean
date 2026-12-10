import BaileyKeating.OrthogonalInteriorPoint
import Mathlib.Analysis.Convex.Measure

/-! # Finite sector volumes, exact scaling, and a positive total volume

The coefficient uses the corrected integral coordinates. Its identification
as the moment's leading asymptotic coefficient is proved separately.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open MeasureTheory Set
open scoped Pointwise
variable {k β : ℕ}

theorem volume_freeRealRegion_lt_top (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    volume (freeRealRegion ε hk hβ hq L)<⊤ :=
  (isBounded_freeRealRegion ε hk hβ hq L).measure_lt_top

theorem nullMeasurableSet_freeRealRegion (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    NullMeasurableSet (freeRealRegion ε hk hβ hq L) volume := by
  letI : FiniteDimensional ℝ (BalanceFreeCell k β → ℝ) := Module.Finite.pi
  exact (convex_freeRealRegion ε hk hβ hq L).nullMeasurableSet volume

theorem volume_frontier_freeRealRegion (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    volume (frontier (freeRealRegion ε hk hβ hq L))=0 := by
  letI : FiniteDimensional ℝ (BalanceFreeCell k β → ℝ) := Module.Finite.pi
  exact (convex_freeRealRegion ε hk hβ hq L).addHaar_frontier volume

theorem volume_freeRealRegion_dilate (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (a : ℝ) (ha : 0<a) :
    volume (freeRealRegion ε hk hβ hq a)=
      ENNReal.ofReal (a^((k*β)*(2*(k*β)-1)-k))*volume (freeRealRegion ε hk hβ hq 1) := by
  letI : FiniteDimensional ℝ (BalanceFreeCell k β → ℝ) := Module.Finite.pi
  rw [freeRealRegion_pos_dilate ε hk hβ hq a ha]
  change volume (a • freeRealRegion ε hk hβ hq 1)=_
  rw [Measure.addHaar_smul_of_nonneg volume ha.le,finrank_freeCoordinates hk hβ hq]

def sectorVolume (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) : ℝ :=
  (volume (freeRealRegion ε hk hβ hq 1)).toReal

theorem sectorVolume_nonneg (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) : 0≤sectorVolume ε hk hβ hq :=
  ENNReal.toReal_nonneg

theorem realVolume_freeRealRegion_dilate (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (a : ℝ) (ha : 0<a) :
    (volume (freeRealRegion ε hk hβ hq a)).toReal=
      a^((k*β)*(2*(k*β)-1)-k)*sectorVolume ε hk hβ hq := by
  rw [volume_freeRealRegion_dilate ε hk hβ hq a ha,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  rfl

theorem positive_sectorVolume_pos (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    0<sectorVolume (fun _ => false) hk hβ hq := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt (Measure.measure_pos_of_nonempty_interior volume
      ⟨positiveInteriorPoint k β,positiveInteriorPoint_mem_interior hk hβ hq⟩)
  · exact ne_of_lt (volume_freeRealRegion_lt_top _ hk hβ hq 1)

/-- Sum over all sign labels, with ordinary product Lebesgue measure in each corrected chart. -/
def leadingVolume (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) : ℝ :=
  ∑ ε : Fin (2*(k*β)) → Bool,sectorVolume ε hk hβ hq

theorem leadingVolume_pos (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    0<leadingVolume hk hβ hq := by
  classical
  exact (positive_sectorVolume_pos hk hβ hq).trans_le
    (Finset.single_le_sum (fun ε _ => sectorVolume_nonneg ε hk hβ hq) (Finset.mem_univ _))

end BaileyKeating.Orthogonal
