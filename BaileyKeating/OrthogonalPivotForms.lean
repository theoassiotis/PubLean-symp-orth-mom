import BaileyKeating.OrthogonalCoordinateSplit
import BaileyKeating.OrthogonalNormalizedBalance

/-! # Unit-scaled pivots and the integral triangular balance system -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R] {k β : ℕ}

def pivotScale (ε : Fin (2*(k*β)) → Bool) : Option (Fin (k-1)) → ℤ
  | none => anchorUnit ε β
  | some j => balanceRowSign ε β (j.val+1)*pairFactor ε (2*(j.val+1)*β)

theorem pivotScale_sq (ε : Fin (2*(k*β)) → Bool) (p : Option (Fin (k-1))) : pivotScale ε p^2=1 := by
  cases p with
  | none => exact anchorUnit_sq ε β
  | some j => simp only [pivotScale,mul_pow,balanceRowSign_sq,pairFactor_sq,one_mul]

def weightedCellBalance (R : Type*) [CommRing R] (ε : Fin (2*(k*β)) → Bool) (i : ℕ) :
    CellVector (2*(k*β)-1) R →ₗ[R] R :=
  (balanceRowSign ε β i : R) • cellSectorBalance R ε i

@[simp] theorem weightedCellBalance_apply (ε : Fin (2*(k*β)) → Bool) (i : ℕ)
    (v : CellVector (2*(k*β)-1) R) :
    weightedCellBalance R ε i v=(balanceRowSign ε β i : R)*cellSectorBalance R ε i v := rfl

def scaledPivotVector (ε : Fin (2*(k*β)) → Bool) (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β)
    (p : Option (Fin (k-1))) (z : R) : CellVector (2*(k*β)-1) R :=
  Pi.single (balancePivotCell hk hβ hq p) ((pivotScale ε p : R)*z)

theorem row_boundary_positive {m : ℕ} (ε : Fin m → Bool) (β n : ℕ) :
    balanceRowSign ε β n*pairFactor ε (2*n*β)*
      (balanceRowSign ε β n*pairFactor ε (2*n*β))=1 := by
  calc
    _ = balanceRowSign ε β n^2*pairFactor ε (2*n*β)^2 := by ring
    _ = _ := by rw [balanceRowSign_sq,pairFactor_sq,one_mul]

theorem row_boundary_negative {m : ℕ} (ε : Fin m → Bool) (β i n : ℕ) (hi : i+1=n) :
    balanceRowSign ε β i*pairFactor ε (2*n*β-1)*
      (balanceRowSign ε β n*pairFactor ε (2*n*β))=1 := by
  subst n
  rw [balanceRowSign_succ]
  calc
    _ = balanceRowSign ε β i^2*pairFactor ε (2*(i+1)*β-1)^2*
        pairFactor ε (2*(i+1)*β)^2 := by ring
    _ = _ := by rw [balanceRowSign_sq,pairFactor_sq,pairFactor_sq,one_mul,one_mul]

theorem weightedCellBalance_single_some (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (i : ℕ) (j : Fin (k-1)) (z : R) :
    weightedCellBalance R ε i (scaledPivotVector ε hk hβ hq (some j) z)=
      (if i=j.val+1 then z else 0)-(if i+1=j.val+1 then z else 0) := by
  rw [weightedCellBalance_apply,cellSectorBalance_apply,scaledPivotVector,extendCellVector_single]
  change (balanceRowSign ε β i : R)*ringSectorBalance ε
    (arraySingle (4*(j.val+1)*β-2) 0 ((pivotScale ε (some j) : R)*z)) β i=_
  rw [ringSectorBalance_boundary_single ε β (j.val+1) i hβ (by omega)]
  by_cases hp : i=j.val+1
  · have hn : ¬i+1=j.val+1 := by omega
    simp only [if_pos hp,if_neg hn,sub_zero,pivotScale,Int.cast_mul]
    rw [hp]
    have h := row_boundary_positive ε β (j.val+1)
    have hc : (balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R)*
        ((balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R))=1 := by
      have hh := congrArg (Int.castRingHom R) h
      simpa only [map_mul,map_one] using hh
    calc
      _ = ((balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R)*
        ((balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R)))*z := by ring
      _ = _ := by rw [hc,one_mul]
  · by_cases hn : i+1=j.val+1
    · simp only [if_neg hp,if_pos hn,zero_sub,pivotScale,Int.cast_mul]
      have h := row_boundary_negative ε β i (j.val+1) hn
      have hc : (balanceRowSign ε β i : R)*(pairFactor ε (2*(j.val+1)*β-1) : R)*
          ((balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R))=1 := by
        have hh := congrArg (Int.castRingHom R) h
        simpa only [map_mul,map_one] using hh
      calc
        _ = -((balanceRowSign ε β i : R)*(pairFactor ε (2*(j.val+1)*β-1) : R)*
          ((balanceRowSign ε β (j.val+1) : R)*(pairFactor ε (2*(j.val+1)*β) : R)))*z := by ring
        _ = _ := by rw [hc]; ring
    · simp only [if_neg hp,if_neg hn,sub_self,mul_zero]

theorem weightedCellBalance_single_none (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (i : ℕ) (z : R) :
    weightedCellBalance R ε i (scaledPivotVector ε hk hβ hq none z)=if i=0 then 2*z else 0 := by
  rw [weightedCellBalance_apply,cellSectorBalance_apply,scaledPivotVector,extendCellVector_single]
  change (balanceRowSign ε β i : R)*ringSectorBalance ε (arraySingle 1 0 ((anchorUnit ε β : R)*z)) β i=_
  rw [ringSectorBalance_anchor_single ε β i hβ]
  by_cases hi : i=0
  · simp only [if_pos hi]
    rw [hi,balanceRowSign_zero,Int.cast_one,one_mul]
    have hc : (anchorUnit ε β : R)^2=1 := by
      have hh := congrArg (Int.castRingHom R) (anchorUnit_sq ε β)
      simpa only [map_pow,map_one] using hh
    calc
      _ = 2*(anchorUnit ε β : R)^2*z := by ring
      _ = _ := by rw [hc,mul_one]
  · simp only [if_neg hi,mul_zero]

theorem sum_fin_delta (k n : ℕ) (z : R) :
    (∑ i : Fin k,if i.val=n then z else 0)=if n<k then z else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i=n then z else 0) k]
  simpa only [Nat.zero_add,Nat.zero_le,true_and] using sum_range_hit 0 k n z

section Normalized
variable [IsDomain R] [CharZero R]

theorem normalizedBalance_single_some (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (j : Fin (k-1)) (z : R) :
    normalizedBalanceLinear R ε (scaledPivotVector ε hk hβ hq (some j) z)=0 := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : R)≠0)
  rw [mul_zero,normalizedBalance_twice]
  change (∑ i : Fin k,weightedCellBalance R ε i.val _)=0
  simp only [weightedCellBalance_single_some,Finset.sum_sub_distrib]
  have he (i : Fin k) : (if i.val+1=j.val+1 then z else 0)=(if i.val=j.val then z else 0) := by
    simp only [Nat.add_right_cancel_iff]
  simp only [he,sum_fin_delta,if_pos (by have := j.isLt; omega : j.val+1<k),
    if_pos (by have := j.isLt; omega : j.val<k),sub_self]

theorem normalizedBalance_single_none (ε : Fin (2*(k*β)) → Bool)
    (hk : 0<k) (hβ : 0<β) (hq : 2≤k*β) (z : R) :
    normalizedBalanceLinear R ε (scaledPivotVector ε hk hβ hq none z)=z := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : R)≠0)
  rw [normalizedBalance_twice]
  change (∑ i : Fin k,weightedCellBalance R ε i.val _)=2*z
  simp only [weightedCellBalance_single_none,sum_fin_delta,if_pos hk]
end Normalized
end BaileyKeating.Orthogonal
