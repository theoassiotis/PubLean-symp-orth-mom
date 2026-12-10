import BaileyKeating.OrthogonalPivotCells

/-! # Splitting the corrected orthogonal free and pivot coordinates -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def sourceRestrict (v : CellVector (2*(k*β)-1) R) : BalanceFreeCell k β → R := fun c => v c.val

def sourceAssemble (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R) : CellVector (2*(k*β)-1) R := by
  classical
  exact fun c => if hc : IsBalancePivot k β c then
    z ((balancePivotEquiv hk hβ hq).symm ⟨c, hc⟩) else u ⟨c, hc⟩

omit [CommRing R] in
@[simp] theorem sourceAssemble_free (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) (z : Option (Fin (k-1)) → R) (c : BalanceFreeCell k β) :
    sourceAssemble hk hβ hq u z c.val = u c := by
  classical
  simp [sourceAssemble, c.property]

omit [CommRing R] in
@[simp] theorem sourceAssemble_pivot (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) (z : Option (Fin (k-1)) → R) (i : Option (Fin (k-1))) :
    sourceAssemble hk hβ hq u z (balancePivotCell hk hβ hq i) = z i := by
  classical
  have hp := (balancePivotEquiv hk hβ hq i).property
  change IsBalancePivot k β (balancePivotCell hk hβ hq i) at hp
  simp only [sourceAssemble, dif_pos hp]
  change z ((balancePivotEquiv hk hβ hq).symm (balancePivotEquiv hk hβ hq i)) = _
  rw [Equiv.symm_apply_apply]

omit [CommRing R] in
@[simp] theorem sourceRestrict_assemble (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) (z : Option (Fin (k-1)) → R) :
    sourceRestrict (sourceAssemble hk hβ hq u z) = u := by
  funext c
  exact sourceAssemble_free hk hβ hq u z c

omit [CommRing R] in
theorem sourceAssemble_restrict (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β)
    (v : CellVector (2*(k*β)-1) R) :
    sourceAssemble hk hβ hq (sourceRestrict v) (fun i => v (balancePivotCell hk hβ hq i)) = v := by
  classical
  funext c
  by_cases hc : IsBalancePivot k β c
  · obtain ⟨i, rfl⟩ := (isBalancePivot_iff_mem_range hk hβ hq c).mp hc
    exact sourceAssemble_pivot hk hβ hq _ _ i
  · exact sourceAssemble_free hk hβ hq _ _ ⟨c, hc⟩

theorem sourceAssemble_decomposition (hk : 0 < k) (hβ : 0 < β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) (z : Option (Fin (k-1)) → R) :
    sourceAssemble hk hβ hq u z = sourceAssemble hk hβ hq u 0 +
      ∑ i, Pi.single (balancePivotCell hk hβ hq i) (z i) := by
  classical
  funext c
  by_cases hc : IsBalancePivot k β c
  · obtain ⟨i, rfl⟩ := (isBalancePivot_iff_mem_range hk hβ hq c).mp hc
    simp only [sourceAssemble_pivot, Pi.zero_apply, Pi.add_apply, sum_apply, zero_add]
    symm
    trans (Pi.single (balancePivotCell hk hβ hq i) (z i) : CellVector (2*(k*β)-1) R) (balancePivotCell hk hβ hq i)
    · apply Finset.sum_eq_single i
      · intro j _ hji
        exact Pi.single_eq_of_ne (M := fun _ => R) (fun h => hji ((balancePivotCell_injective hk hβ hq h).symm)) (z j)
      · simp
    · simp
  · have he (i : Option (Fin (k-1))) : balancePivotCell hk hβ hq i ≠ c := by
      intro h
      exact hc ((isBalancePivot_iff_mem_range hk hβ hq c).mpr ⟨i, h⟩)
    change sourceAssemble hk hβ hq u z (⟨c, hc⟩ : BalanceFreeCell k β).val = _
    rw [sourceAssemble_free]
    change u ⟨c, hc⟩ = sourceAssemble hk hβ hq u 0 (⟨c, hc⟩ : BalanceFreeCell k β).val + _
    rw [sourceAssemble_free]
    simp only [sum_apply]
    have hz : (∑ i, (Pi.single (balancePivotCell hk hβ hq i) (z i) : CellVector (2*(k*β)-1) R) c) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Pi.single_eq_of_ne (M := fun _ => R) (Ne.symm (he i)) (z i)
    rw [hz, add_zero]

end BaileyKeating.Orthogonal
