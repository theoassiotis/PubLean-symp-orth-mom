import BaileyKeating.OrthogonalRegionVolume
import BaileyKeating.OrthogonalFreeRegionLattice
import BaileyKeating.ConvexBoundedLatticeEstimate
import BaileyKeating.SymplecticVolumeAsymptotic

/-! # The orthogonal moment asymptotic in the corrected integral coordinates

All sign sectors occur in the exact Haar/count identity. Thin, empty and
strict-facet sectors are included in the estimate. The positive leading
constant is the sum of their volumes in the corrected charts, rather than
the paper's noninjective printed projection.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open MeasureTheory Set Filter Asymptotics
open scoped Pointwise Topology
variable {k β : ℕ}

theorem sector_lattice_volume_error_bound (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ B : ℝ, 0≤B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      |(Nat.card (IntegerDilatedFreeRegionPoints ε hk hβ hq N) : ℝ)-
        sectorVolume ε hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)| ≤
        B*(N : ℝ)^((k*β)*(2*(k*β)-1)-k-1) := by
  obtain ⟨B,hB,N₀,h⟩ := convex_unitCube_lattice_count_error
    (convex_freeRealRegion ε hk hβ hq 1) (freeRealRegion_subset_cube ε hk hβ hq 1)
  refine ⟨B,hB,N₀,?_⟩
  intro N hN
  have hh := h N hN
  rw [card_balanceFreeCell hk hβ hq] at hh
  simpa only [sectorVolume,mul_comm (volume (freeRealRegion ε hk hβ hq 1)).toReal] using hh

/-- Quantitative volume asymptotic for the actual orthogonal Haar moment. -/
theorem momentSO_volume_error_bound (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ B : ℝ, 0≤B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      |Analytic.momentSO N k β-leadingVolume hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)| ≤
        B*(N : ℝ)^((k*β)*(2*(k*β)-1)-k-1) := by
  classical
  choose B hB N₀ hbound using fun ε => sector_lattice_volume_error_bound ε hk hβ hq
  refine ⟨∑ ε,B ε,Finset.sum_nonneg (fun ε _ => hB ε),max 1 (Finset.univ.sup N₀),?_⟩
  intro N hN
  have hpos : 0<N := by omega
  have hlarge (ε : Fin (2*(k*β)) → Bool) : N₀ ε≤N :=
    (Finset.le_sup (f := N₀) (Finset.mem_univ ε)).trans (le_max_right _ _ |>.trans hN)
  rw [momentSO_eq_sum_integerDilatedFreeRegionPoints hk hβ hq N hpos]
  have he : (∑ ε,(Nat.card (IntegerDilatedFreeRegionPoints ε hk hβ hq N) : ℝ))-
      leadingVolume hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)=
      ∑ ε,((Nat.card (IntegerDilatedFreeRegionPoints ε hk hβ hq N) : ℝ)-
        sectorVolume ε hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)) := by
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    rfl
  rw [he]
  calc
    _ ≤ ∑ ε,|(Nat.card (IntegerDilatedFreeRegionPoints ε hk hβ hq N) : ℝ)-
        sectorVolume ε hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ε,B ε*(N : ℝ)^((k*β)*(2*(k*β)-1)-k-1) :=
      Finset.sum_le_sum (fun ε _ => hbound ε N (hlarge ε))
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem momentSO_volume_isBigO (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    (fun N : ℕ => Analytic.momentSO N k β-
      leadingVolume hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)) =O[atTop]
    (fun N : ℕ => (N : ℝ)^((k*β)*(2*(k*β)-1)-k-1)) := by
  obtain ⟨B,_,N₀,h⟩ := momentSO_volume_error_bound hk hβ hq
  apply Asymptotics.IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hp : (0 : ℝ)≤(N : ℝ)^((k*β)*(2*(k*β)-1)-k-1) := pow_nonneg (Nat.cast_nonneg N) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using h N hN

theorem freeDimension_pos (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    0<(k*β)*(2*(k*β)-1)-k := by
  have hp := Nat.mul_pos hk hβ
  have hle := Nat.le_mul_of_pos_right k hβ
  have hq' : 3≤2*(k*β)-1 := by omega
  have hm := Nat.mul_le_mul_left (k*β) hq'
  apply Nat.sub_pos_of_lt
  nlinarith

theorem momentSO_normalized_tendsto (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Tendsto (fun N : ℕ => Analytic.momentSO N k β/(N : ℝ)^((k*β)*(2*(k*β)-1)-k))
      atTop (𝓝 (leadingVolume hk hβ hq)) := by
  obtain ⟨B,_,N₀,h⟩ := momentSO_volume_error_bound hk hβ hq
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop B)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  rw [Real.norm_eq_abs]
  exact normalized_power_error (freeDimension_pos hk hβ hq)
    (Nat.cast_pos.mpr (by omega)) (h N (by omega))

theorem momentSO_isEquivalent_volume (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    (fun N : ℕ => Analytic.momentSO N k β) ~[atTop]
    (fun N : ℕ => leadingVolume hk hβ hq*(N : ℝ)^((k*β)*(2*(k*β)-1)-k)) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have h := (momentSO_normalized_tendsto hk hβ hq).div_const (leadingVolume hk hβ hq)
    simpa only [div_self (ne_of_gt (leadingVolume_pos hk hβ hq)),div_div,mul_comm] using h
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact mul_ne_zero (ne_of_gt (leadingVolume_pos hk hβ hq))
      (pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr (by omega) : (0 : ℝ)<(N : ℝ))))

end BaileyKeating.Orthogonal
