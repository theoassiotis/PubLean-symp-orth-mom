import BaileyKeating.OrthogonalTriangularBalances

/-! # Integral elimination of all orthogonal balance variables

The corrected chart works for every sign profile when k*beta>=2. Its free
coordinates range over the full integer lattice; no parity restriction is
introduced by the normalized total balance.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def pivotValues (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) : Option (Fin (k-1)) → R
  | none => -normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)
  | some j => (∑ i ∈ range (j.val+1),weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0))-
      2*normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)

def balanceReconstruct (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (u : BalanceFreeCell k β → R) : CellVector (2*(k*β)-1) R :=
  scaledAssemble ε hk hβ hq u (pivotValues ε hk hβ hq u)

@[simp] theorem sourceRestrict_balanceReconstruct (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R) :
    sourceRestrict (balanceReconstruct ε hk hβ hq u)=u :=
  sourceRestrict_scaledAssemble ε hk hβ hq u _

theorem pivotValues_boundary (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (n : ℕ) (hn : 0<n ∧ n<k) :
    BaileyKeating.boundaryValue (pivotValues ε hk hβ hq u) n=
      (∑ i ∈ range n,weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0))-
        2*normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0) := by
  simp only [BaileyKeating.boundaryValue,dif_pos hn,pivotValues,Nat.sub_add_cancel hn.1]

section Domain
variable [IsDomain R] [CharZero R]

theorem balanceReconstruct_balanced (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R) :
    RingSectorBalanced k β ε (extendCellVector (balanceReconstruct ε hk hβ hq u)) := by
  apply (ringSectorBalanced_normalized_iff ε hk _).mpr
  constructor
  · intro i hi
    unfold balanceReconstruct
    rw [weightedBalance_scaledAssemble,pivotValues_boundary ε hk hβ hq u (i+1) ⟨by omega,hi⟩]
    by_cases hz : i=0
    · subst i
      simp only [Nat.zero_add,ite_true,BaileyKeating.boundaryValue_zero,pivotValues,sum_range_one]
      ring
    · rw [if_neg hz,pivotValues_boundary ε hk hβ hq u i ⟨by omega,by omega⟩,sum_range_succ]
      ring
  · rw [balanceReconstruct,normalizedBalance_scaledAssemble]
    exact add_neg_cancel _

theorem scaledAssemble_balanced_pivots (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (u : BalanceFreeCell k β → R)
    (z : Option (Fin (k-1)) → R)
    (hz : RingSectorBalanced k β ε (extendCellVector (scaledAssemble ε hk hβ hq u z))) :
    z=pivotValues ε hk hβ hq u := by
  have hn := (ringSectorBalanced_normalized_iff ε hk _).mp hz
  have ht : normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)+z none=0 := by
    rw [← normalizedBalance_scaledAssemble ε hk hβ hq u z]
    exact hn.2
  have hb (n : ℕ) (hnk : n<k) : BaileyKeating.boundaryValue z n=
      (∑ i ∈ range n,weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0))+
        (if n=0 then 0 else 2*z none) := by
    induction n with
    | zero => simp only [BaileyKeating.boundaryValue_zero,range_zero,sum_empty,ite_true,add_zero]
    | succ n ih =>
      have he := hn.1 n hnk
      rw [weightedBalance_scaledAssemble,ih (by omega)] at he
      rw [sum_range_succ]
      by_cases h0 : n=0
      · simp [h0] at he ⊢
        linear_combination -he
      · simp only [if_neg h0,if_neg (Nat.succ_ne_zero n)] at he ⊢
        linear_combination -he
  funext j
  cases j with
  | none => change z none= -normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0); linear_combination ht
  | some j =>
    have h := hb (j.val+1) (by have := j.isLt; omega)
    rw [BaileyKeating.boundaryValue_succ,if_neg (by omega : ¬j.val+1=0)] at h
    change z (some j)=(∑ i ∈ range (j.val+1),weightedCellBalance R ε i (sourceAssemble hk hβ hq u 0))-
      2*normalizedBalanceLinear R ε (sourceAssemble hk hβ hq u 0)
    linear_combination h+2*ht

theorem balanceReconstruct_restrict (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (v : CellVector (2*(k*β)-1) R)
    (hv : RingSectorBalanced k β ε (extendCellVector v)) :
    balanceReconstruct ε hk hβ hq (sourceRestrict v)=v := by
  have ha := scaledAssemble_restrict ε hk hβ hq v
  have hb : RingSectorBalanced k β ε (extendCellVector
      (scaledAssemble ε hk hβ hq (sourceRestrict v)
        (fun p => (pivotScale ε p : R)*v (balancePivotCell hk hβ hq p)))) := by
    rw [ha]
    exact hv
  have hz := scaledAssemble_balanced_pivots ε hk hβ hq (sourceRestrict v) _ hb
  rw [balanceReconstruct,← hz,ha]

abbrev BalancedVectors (ε : Fin (2*(k*β)) → Bool) (R : Type*) [CommRing R] :=
  {v : CellVector (2*(k*β)-1) R // RingSectorBalanced k β ε (extendCellVector v)}

/-- Over both integers and reals, the entire free-coordinate space parametrizes exactly the balanced arrays. -/
def balanceCoordinateEquiv (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) :
    (BalanceFreeCell k β → R) ≃ BalancedVectors ε R where
  toFun u := ⟨balanceReconstruct ε hk hβ hq u,balanceReconstruct_balanced ε hk hβ hq u⟩
  invFun v := sourceRestrict v.val
  left_inv := sourceRestrict_balanceReconstruct ε hk hβ hq
  right_inv v := Subtype.ext (balanceReconstruct_restrict ε hk hβ hq v.val v.property)
end Domain
end BaileyKeating.Orthogonal
