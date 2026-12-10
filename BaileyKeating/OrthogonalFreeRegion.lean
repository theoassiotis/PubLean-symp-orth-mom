import BaileyKeating.OrthogonalReconstructionMaps

/-! # The orthogonal regions in genuine free integer coordinates

These corrected coordinates have q(2q-1)-k entries. Integral reconstruction
preserves the actual source sign inequalities and gives the standard integer
lattice, without an index or congruence correction.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Set
variable {k β : ℕ}

def freeRealRegion (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (L : ℝ) : Set (BalanceFreeCell k β → ℝ) :=
  {u | balanceReconstruct ε hk hβ hq u∈realReducedSectorRegion k β ε L}

theorem freeRealRegion_eq_image (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    freeRealRegion ε hk hβ hq L=sourceRestrict '' realReducedSectorRegion k β ε L := by
  ext u
  constructor
  · intro hu
    exact ⟨balanceReconstruct ε hk hβ hq u,hu,sourceRestrict_balanceReconstruct ε hk hβ hq u⟩
  · rintro ⟨v,hv,rfl⟩
    change balanceReconstruct ε hk hβ hq (sourceRestrict v)∈realReducedSectorRegion k β ε L
    rw [balanceReconstruct_restrict ε hk hβ hq v
      ((ringSectorBalanced_real_iff k β ε _).mpr hv.2.2)]
    exact hv

def freeRealRegionEquiv (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    realReducedSectorRegion k β ε L ≃ freeRealRegion ε hk hβ hq L where
  toFun v := ⟨sourceRestrict v.val,by
    rw [freeRealRegion_eq_image]
    exact ⟨v.val,v.property,rfl⟩⟩
  invFun u := ⟨balanceReconstruct ε hk hβ hq u.val,u.property⟩
  left_inv v := Subtype.ext (balanceReconstruct_restrict ε hk hβ hq v.val
    ((ringSectorBalanced_real_iff k β ε _).mpr v.property.2.2))
  right_inv u := Subtype.ext (sourceRestrict_balanceReconstruct ε hk hβ hq u.val)

theorem convex_freeRealRegion (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    Convex ℝ (freeRealRegion ε hk hβ hq L) := by
  rw [freeRealRegion_eq_image]
  exact (convex_realReducedSectorRegion k β ε L).linear_image (balanceRestrictLinear ℝ k β)

theorem freeRealRegion_subset_cube (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    freeRealRegion ε hk hβ hq L ⊆ Set.Icc 0 (fun _ => L) := by
  rw [freeRealRegion_eq_image]
  rintro u ⟨v,hv,rfl⟩
  have hc := realReducedSectorRegion_subset_cube k β ε L hv
  exact ⟨fun c => hc.1 c.val,fun c => hc.2 c.val⟩

theorem isBounded_freeRealRegion (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (L : ℝ) :
    Bornology.IsBounded (freeRealRegion ε hk hβ hq L) :=
  (isCompact_Icc : IsCompact (Set.Icc (0 : BalanceFreeCell k β → ℝ) (fun _ => L))).isBounded.subset
    (freeRealRegion_subset_cube ε hk hβ hq L)

theorem freeRealRegion_pos_dilate (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (a : ℝ) (ha : 0<a) :
    freeRealRegion ε hk hβ hq a=(fun u => a • u) '' freeRealRegion ε hk hβ hq 1 := by
  rw [freeRealRegion_eq_image,realReducedSectorRegion_pos_dilate k β ε a ha,freeRealRegion_eq_image]
  ext u
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨sourceRestrict v,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨a • v,⟨v,hv,rfl⟩,rfl⟩

theorem finrank_freeCoordinates (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Module.finrank ℝ (BalanceFreeCell k β → ℝ)=(k*β)*(2*(k*β)-1)-k := by
  rw [Module.finrank_pi,card_balanceFreeCell hk hβ hq]
end BaileyKeating.Orthogonal
