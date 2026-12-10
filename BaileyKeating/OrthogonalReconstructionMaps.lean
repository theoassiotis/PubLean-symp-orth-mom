import BaileyKeating.OrthogonalCoordinateElimination

/-! # The corrected chart is integer-linear and has the required dimension -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R S : Type*} [CommRing R] [CommRing S] {k β : ℕ}

theorem RingSectorBalanced.map (ε : Fin (2*(k*β)) → Bool) (f : R →+* S)
    {x : RingGrid R} (hx : RingSectorBalanced k β ε x) :
    RingSectorBalanced k β ε (fun r j => f (x r j)) := by
  intro i
  rw [ringSectorBalance_map,hx i,map_zero]

theorem balanceReconstruct_map [IsDomain R] [CharZero R] [IsDomain S] [CharZero S]
    (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (f : R →+* S) (u : BalanceFreeCell k β → R) :
    balanceReconstruct ε hk hβ hq (fun c => f (u c))=
      fun c => f (balanceReconstruct ε hk hβ hq u c) := by
  let v : CellVector (2*(k*β)-1) S := fun c => f (balanceReconstruct ε hk hβ hq u c)
  have hb : RingSectorBalanced k β ε (extendCellVector v) := by
    dsimp only [v]
    rw [extendCellVector_map f (map_zero f)]
    exact (balanceReconstruct_balanced ε hk hβ hq u).map ε f
  have he := balanceReconstruct_restrict ε hk hβ hq v hb
  have hr : sourceRestrict v=fun c => f (u c) := by
    funext c
    exact congrArg f (congrFun (sourceRestrict_balanceReconstruct ε hk hβ hq u) c)
  rw [hr] at he
  exact he

def balanceRestrictLinear (R : Type*) [CommRing R] (k β : ℕ) :
    CellVector (2*(k*β)-1) R →ₗ[R] (BalanceFreeCell k β → R) where
  toFun := sourceRestrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def balancedCellSubmodule (R : Type*) [CommRing R] (ε : Fin (2*(k*β)) → Bool) :
    Submodule R (CellVector (2*(k*β)-1) R) where
  carrier := {v | RingSectorBalanced k β ε (extendCellVector v)}
  zero_mem' := by
    intro i
    rw [← cellSectorBalance_apply,map_zero]
  add_mem' := by
    intro v w hv hw i
    rw [← cellSectorBalance_apply,map_add,cellSectorBalance_apply,cellSectorBalance_apply,
      hv i,hw i,add_zero]
  smul_mem' := by
    intro a v hv i
    rw [← cellSectorBalance_apply,map_smul,cellSectorBalance_apply,hv i,smul_zero]

def balancedLinearEquiv [IsDomain R] [CharZero R] (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    (BalanceFreeCell k β → R) ≃ₗ[R] balancedCellSubmodule R ε :=
  { balanceCoordinateEquiv ε hk hβ hq with
    map_add' := by
      intro u w
      apply Subtype.ext
      have hv := balanceReconstruct_restrict ε hk hβ hq
        (balanceReconstruct ε hk hβ hq u+balanceReconstruct ε hk hβ hq w)
        ((balancedCellSubmodule R ε).add_mem
          (balanceReconstruct_balanced ε hk hβ hq u) (balanceReconstruct_balanced ε hk hβ hq w))
      have hr : sourceRestrict (balanceReconstruct ε hk hβ hq u+balanceReconstruct ε hk hβ hq w)=u+w := by
        change balanceRestrictLinear R k β (_+_)=_
        rw [map_add]
        change sourceRestrict (balanceReconstruct ε hk hβ hq u)+
          sourceRestrict (balanceReconstruct ε hk hβ hq w)=u+w
        rw [sourceRestrict_balanceReconstruct,sourceRestrict_balanceReconstruct]
      rw [hr] at hv
      exact hv
    map_smul' := by
      intro a u
      apply Subtype.ext
      have hv := balanceReconstruct_restrict ε hk hβ hq (a • balanceReconstruct ε hk hβ hq u)
        ((balancedCellSubmodule R ε).smul_mem a (balanceReconstruct_balanced ε hk hβ hq u))
      have hr : sourceRestrict (a • balanceReconstruct ε hk hβ hq u)=a • u := by
        change balanceRestrictLinear R k β (a • _)=_
        rw [map_smul]
        change a • sourceRestrict (balanceReconstruct ε hk hβ hq u)=a • u
        rw [sourceRestrict_balanceReconstruct]
      rw [hr] at hv
      exact hv }

/-- The full k balances have rank k in every sign sector; nonempty regions can still have boundary faces. -/
theorem finrank_balancedCellSubmodule (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Module.finrank ℝ (balancedCellSubmodule ℝ ε)=(k*β)*(2*(k*β)-1)-k := by
  rw [← (balancedLinearEquiv (R := ℝ) ε hk hβ hq).finrank_eq,Module.finrank_pi,card_balanceFreeCell hk hβ hq]

def balanceSystemLinear (R : Type*) [CommRing R] (ε : Fin (2*(k*β)) → Bool) :
    CellVector (2*(k*β)-1) R →ₗ[R] (Fin k → R) :=
  LinearMap.pi (fun i => cellSectorBalance R ε i.val)

theorem ker_balanceSystemLinear (ε : Fin (2*(k*β)) → Bool) :
    LinearMap.ker (balanceSystemLinear R ε)=balancedCellSubmodule R ε := by
  ext v
  change (balanceSystemLinear R ε v=0) ↔ RingSectorBalanced k β ε (extendCellVector v)
  simp only [funext_iff,balanceSystemLinear,LinearMap.pi_apply,Pi.zero_apply,
    cellSectorBalance_apply,RingSectorBalanced]

/-- Every sign profile has exactly k independent real balance equations away from the exceptional pair. -/
theorem finrank_balanceSystem_range (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    Module.finrank ℝ (LinearMap.range (balanceSystemLinear ℝ ε))=k := by
  have hc := Fintype.card_le_of_injective (balancePivotCell hk hβ hq)
    (balancePivotCell_injective hk hβ hq)
  rw [Fintype.card_option,Fintype.card_fin,card_reducedCell] at hc
  have hr := LinearMap.finrank_range_add_finrank_ker (balanceSystemLinear ℝ ε)
  rw [ker_balanceSystemLinear,finrank_balancedCellSubmodule ε hk hβ hq,
    finrank_reducedCellVector] at hr
  omega

end BaileyKeating.Orthogonal
