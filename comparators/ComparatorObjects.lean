import BaileyKeating.OrthogonalMoments
import BaileyKeating.OrthogonalReducedWeights
import BaileyKeating.SourceRealRegion
import BaileyKeating.Constraints
import BaileyKeating.GeneralPatterns
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.Asymptotics.Defs

/-! The statement interfaces use the existing groups, moments, arrays and
coordinate charts. These local definitions expose their volume and
symmetry-point specializations without importing the target proofs. -/
noncomputable section

namespace BaileyKeating.ComparatorChecks

open MeasureTheory

def spVolume {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) : ℝ :=
  (volume (sourceRealRegion hk hβ 1)).toReal

abbrev reducedSector (N k β : ℕ) (ε : Fin (2 * (k * β)) → Bool) :=
  {y : Grid // ReducedPattern (2 * (k * β) - 1) N y ∧
    Orthogonal.ReducedSectorSigns N ε y ∧ Orthogonal.ReducedSectorBalanced k β ε y}

def symmetryIntegral (N s : ℕ) : ℂ :=
  ∫ g : Analytic.Sp N, Analytic.charDet g 1 ^ s ∂Analytic.spHaar N

def symmetryUnitRegion (s : ℕ) : Set (CellVector s ℝ) :=
  {v | RealReducedPattern s 1 (extendCellVector v)}

def symmetryConstant (s : ℕ) : ℝ :=
  (∏ j ∈ Finset.range s, ((2 * j + 1).doubleFactorial : ℝ))⁻¹

def symmetryRectangle (s N : ℕ) : TypeC.RectanglePartition s N :=
  ⟨fun _ => ⟨N, Nat.lt_succ_self N⟩, fun _ _ _ => le_rfl⟩

end BaileyKeating.ComparatorChecks
