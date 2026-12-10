import BaileyKeating.OrthogonalMoments
import BaileyKeating.OrthogonalFreeRegion
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Asymptotics.Defs

noncomputable section

namespace BaileyKeating.ComparatorChecks

open MeasureTheory

/-- Sum of the product-Lebesgue volumes in the corrected integral charts. -/
def soVolume {k β : ℕ} (hk : 0 < k) (hβ : 0 < β) (hq : 2 ≤ k * β) : ℝ :=
  ∑ ε : Fin (2 * (k * β)) → Bool, (volume (Orthogonal.freeRealRegion ε hk hβ hq 1)).toReal

end BaileyKeating.ComparatorChecks
