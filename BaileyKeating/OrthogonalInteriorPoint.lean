import BaileyKeating.OrthogonalFreeRegion
import BaileyKeating.OrthogonalTentBalances

/-! # An open cube in the positive orthogonal sector -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Set
variable {k β : ℕ}

def balanceReconstructLinear (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    (BalanceFreeCell k β → ℝ) →ₗ[ℝ] CellVector (2*(k*β)-1) ℝ :=
  (balancedCellSubmodule ℝ ε).subtype.comp (balancedLinearEquiv ε hk hβ hq).toLinearMap

@[simp] theorem balanceReconstructLinear_apply (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → ℝ) :
    balanceReconstructLinear ε hk hβ hq u=balanceReconstruct ε hk hβ hq u := rfl

@[fun_prop] theorem continuous_balanceReconstruct (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Continuous (balanceReconstruct ε hk hβ hq :
      (BalanceFreeCell k β → ℝ) → CellVector (2*(k*β)-1) ℝ) :=
  (balanceReconstructLinear ε hk hβ hq).continuous_of_finiteDimensional

def positiveInteriorPoint (k β : ℕ) : BalanceFreeCell k β → ℝ :=
  sourceRestrict (tentUnitVector (2*(k*β)-1))

theorem reconstruct_positiveInteriorPoint (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    balanceReconstruct (fun _ => false) hk hβ hq (positiveInteriorPoint k β)=
      tentUnitVector (2*(k*β)-1) :=
  balanceReconstruct_restrict _ hk hβ hq _
    ((ringSectorBalanced_real_iff k β _ _).mpr (tentUnitVector_positive_sectorBalanced k β))

def strictPositiveRegion (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    Set (BalanceFreeCell k β → ℝ) :=
  balanceReconstruct (fun _ => false) hk hβ hq ⁻¹' strictCellRegion (2*(k*β)-1) L

theorem isOpen_strictPositiveRegion (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    IsOpen (strictPositiveRegion hk hβ hq L) :=
  (isOpen_strictCellRegion _ L).preimage (continuous_balanceReconstruct _ hk hβ hq)

theorem strictPositiveRegion_subset (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (L : ℝ) (hL : 0≤L) :
    strictPositiveRegion hk hβ hq L ⊆ freeRealRegion (fun _ => false) hk hβ hq L := by
  intro u hu
  refine ⟨strictCellRegion_pattern hL hu, ?_, ?_⟩
  · intro i hi
    cases hi
  · exact (ringSectorBalanced_real_iff k β _ _).mp (balanceReconstruct_balanced _ hk hβ hq u)

theorem positiveInteriorPoint_mem_strict (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    positiveInteriorPoint k β∈strictPositiveRegion hk hβ hq 1 := by
  change balanceReconstruct _ hk hβ hq _ ∈ strictCellRegion _ 1
  rw [reconstruct_positiveInteriorPoint hk hβ hq]
  exact tentUnitVector_strict _

theorem positiveInteriorPoint_mem_interior (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    positiveInteriorPoint k β ∈ interior (freeRealRegion (fun _ => false) hk hβ hq 1) := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset
    ((isOpen_strictPositiveRegion hk hβ hq 1).mem_nhds (positiveInteriorPoint_mem_strict hk hβ hq))
    (strictPositiveRegion_subset hk hβ hq 1 zero_le_one)

theorem positiveInteriorPoint_cube (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    ∃ ε : ℝ, 0<ε ∧
      Set.Icc (fun c => positiveInteriorPoint k β c-ε) (fun c => positiveInteriorPoint k β c+ε)
        ⊆ freeRealRegion (fun _ => false) hk hβ hq 1 := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (isOpen_strictPositiveRegion hk hβ hq 1)
    _ (positiveInteriorPoint_mem_strict hk hβ hq)
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro u hu
  apply strictPositiveRegion_subset hk hβ hq 1 zero_le_one
  apply hsub
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro c
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h := hu.1 c
    linarith
  · have h := hu.2 c
    linarith

end BaileyKeating.Orthogonal
