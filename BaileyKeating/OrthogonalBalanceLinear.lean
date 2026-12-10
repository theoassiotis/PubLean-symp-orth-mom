import BaileyKeating.OrthogonalReducedRegionDilation
import BaileyKeating.ArraySingleRows
import Mathlib.Data.ZMod.Basic

/-! # Integral linear forms for the signed orthogonal balances -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R S : Type*} [CommRing R] [CommRing S]

def pairFactor {m : ℕ} (ε : Fin m → Bool) (j : ℕ) : ℤ :=
  if h : j<m then sectorSign ε ⟨j,h⟩*previousSectorSign ε ⟨j,h⟩ else 1

theorem sectorSign_sq {m : ℕ} (ε : Fin m → Bool) (i : Fin m) : sectorSign ε i^2=1 := by
  cases h : ε i <;> simp [sectorSign,h]

theorem previousSectorSign_sq {m : ℕ} (ε : Fin m → Bool) (i : Fin m) : previousSectorSign ε i^2=1 := by
  unfold previousSectorSign
  split_ifs
  · norm_num
  · exact sectorSign_sq _ _

theorem pairFactor_sq {m : ℕ} (ε : Fin m → Bool) (j : ℕ) : pairFactor ε j^2=1 := by
  unfold pairFactor
  split_ifs
  · rw [mul_pow,sectorSign_sq,previousSectorSign_sq,one_mul]
  · norm_num

theorem pairFactor_mod_two {m : ℕ} (ε : Fin m → Bool) (j : ℕ) : (pairFactor ε j : ZMod 2)=1 := by
  unfold pairFactor previousSectorSign sectorSign
  split_ifs <;> norm_num <;> decide

def dWeight (x : RingGrid R) (j : ℕ) : R :=
  arrayRow x (2*j+1)-2*arrayRow x (2*j)+arrayRow x (2*j-1)

def ringSectorWeight {m : ℕ} (ε : Fin m → Bool) (x : RingGrid R) (j : ℕ) : R :=
  (pairFactor ε j : R)*dWeight x j

def ringSectorBlock {m : ℕ} (ε : Fin m → Bool) (x : RingGrid R) (a β : ℕ) : R :=
  ∑ t ∈ range β,ringSectorWeight ε x (a+t)

def ringSectorBalance {m : ℕ} (ε : Fin m → Bool) (x : RingGrid R) (β i : ℕ) : R :=
  ringSectorBlock ε x (2*i*β) β-ringSectorBlock ε x ((2*i+1)*β) β

def RingSectorBalanced (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (x : RingGrid R) : Prop :=
  ∀ i : Fin k,ringSectorBalance ε x β i.val=0

def dWeightLinear (R : Type*) [CommRing R] (j : ℕ) : RingGrid R →ₗ[R] R :=
  arrayRowLinear R (2*j+1)-2 • arrayRowLinear R (2*j)+arrayRowLinear R (2*j-1)

@[simp] theorem dWeightLinear_apply (j : ℕ) (x : RingGrid R) : dWeightLinear R j x=dWeight x j := by
  simp only [dWeightLinear,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    arrayRowLinear_apply,nsmul_eq_mul,Nat.cast_ofNat,dWeight]

def sectorBlockLinear (R : Type*) [CommRing R] {m : ℕ} (ε : Fin m → Bool) (a β : ℕ) :
    RingGrid R →ₗ[R] R :=
  ∑ t ∈ range β,(pairFactor ε (a+t) : R) • dWeightLinear R (a+t)

@[simp] theorem sectorBlockLinear_apply {m : ℕ} (ε : Fin m → Bool) (a β : ℕ) (x : RingGrid R) :
    sectorBlockLinear R ε a β x=ringSectorBlock ε x a β := by
  simp only [sectorBlockLinear,LinearMap.sum_apply,LinearMap.smul_apply,dWeightLinear_apply,
    smul_eq_mul,ringSectorBlock,ringSectorWeight]

def sectorBalanceLinear (R : Type*) [CommRing R] {m : ℕ} (ε : Fin m → Bool) (β i : ℕ) :
    RingGrid R →ₗ[R] R :=
  sectorBlockLinear R ε (2*i*β) β-sectorBlockLinear R ε ((2*i+1)*β) β

@[simp] theorem sectorBalanceLinear_apply {m : ℕ} (ε : Fin m → Bool) (β i : ℕ) (x : RingGrid R) :
    sectorBalanceLinear R ε β i x=ringSectorBalance ε x β i := by
  simp only [sectorBalanceLinear,LinearMap.sub_apply,sectorBlockLinear_apply,ringSectorBalance]

theorem ringSectorBalance_map {m : ℕ} (ε : Fin m → Bool) (f : R →+* S) (x : RingGrid R) (β i : ℕ) :
    ringSectorBalance ε (fun r j => f (x r j)) β i=f (ringSectorBalance ε x β i) := by
  simp only [ringSectorBalance,ringSectorBlock,ringSectorWeight,dWeight,arrayRow,map_sub,
    map_sum,map_mul,map_add,map_ofNat,map_intCast]

theorem ringSectorBlock_real {m : ℕ} (ε : Fin m → Bool) (x : RealGrid) (a β : ℕ) (ha : a+β≤m) :
    ringSectorBlock ε x a β=realReducedSectorBlock ε x a β := by
  unfold ringSectorBlock realReducedSectorBlock
  apply sum_congr rfl
  intro t ht
  have hl : a+t<m := by have := mem_range.mp ht; omega
  rw [dif_pos hl]
  simp only [ringSectorWeight,pairFactor,dif_pos hl,dWeight,arrayRow,realReducedSectorWeight,
    realRowSum,Int.cast_mul,mul_assoc]

theorem ringSectorBalanced_real_iff (k β : ℕ) (ε : Fin (2*(k*β)) → Bool) (x : RealGrid) :
    RingSectorBalanced k β ε x ↔ RealReducedSectorBalanced k β ε x := by
  have hl (i : Fin k) : 2*i.val*β+β≤2*(k*β) := by
    have h := BaileyKeating.block_end_le (β := β) i.isLt
    simp only [Nat.add_mul] at h
    omega
  simp only [RingSectorBalanced,ringSectorBalance,sub_eq_zero,
    ringSectorBlock_real ε x _ _ (hl _),
    ringSectorBlock_real ε x _ _ (BaileyKeating.block_end_le (β := β) (Fin.isLt _)),
    RealReducedSectorBalanced]

end BaileyKeating.Orthogonal
