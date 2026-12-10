import BaileyKeating.OrthogonalBalanceSingle
import BaileyKeating.SourceCoordinateSplit
import Mathlib.Algebra.CharP.Two

/-! # Even total balances and their integral normalization -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R]

theorem sum_pair_blocks (f : ℕ → R) (k β : ℕ) :
    (∑ i ∈ range k,((∑ t ∈ range β,f (2*i*β+t))+
      ∑ t ∈ range β,f ((2*i+1)*β+t)))=∑ j ∈ range (2*k*β),f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,show 2*(k+1)*β=2*k*β+(β+β) by ring,sum_range_add,sum_range_add]
    simp only [Nat.add_mul,one_mul,Nat.add_assoc]

theorem sum_dWeight (x : RingGrid R) (m : ℕ) :
    (∑ j ∈ range m,dWeight x j)=
      2*(∑ j ∈ range m,arrayRow x (2*j+1))-
        2*(∑ j ∈ range m,arrayRow x (2*j))-arrayRow x (2*m-1) := by
  have hs := Finset.sum_range_sub (fun j => arrayRow x (2*j-1)) m
  have he (j : ℕ) : 2*(j+1)-1=2*j+1 := by omega
  simp only [he,Nat.mul_zero,Nat.zero_sub,arrayRow_zero,sub_zero,Finset.sum_sub_distrib] at hs
  simp only [dWeight,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
  linear_combination -hs

theorem sum_dWeight_modTwo {m : ℕ} (x : RingGrid (ZMod 2))
    (hp : ∀ r j,¬FreeCell (m-1) r j → x r j=0) :
    (∑ j ∈ range m,dWeight x j)=0 := by
  rw [sum_dWeight]
  have hz : arrayRow x (2*m-1)=0 := by
    apply sum_eq_zero
    intro j _
    exact hp _ _ (by unfold FreeCell; omega)
  rw [hz]
  have htwo : (2 : ZMod 2)=0 := rfl
  simp only [htwo,zero_mul,sub_self]

/-- Any signed combination of the k balances is even on integer reduced arrays. -/
theorem weighted_balances_even {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (w : Fin k → ℤ) (hw : ∀ i,(w i : ZMod 2)=1)
    (v : CellVector (2*(k*β)-1) ℤ) :
    Even (∑ i : Fin k,w i*ringSectorBalance ε (extendCellVector v) β i.val) := by
  apply ZMod.intCast_eq_zero_iff_even.mp
  simp only [Int.cast_sum,Int.cast_mul,hw,one_mul]
  have hm (i : Fin k) : ((ringSectorBalance ε (extendCellVector v) β i.val : ℤ) : ZMod 2)=
      ringSectorBalance ε (fun r j => ((extendCellVector v r j : ℤ) : ZMod 2)) β i.val :=
    by
      have h := ringSectorBalance_map (R := ℤ) (S := ZMod 2) ε
        (Int.castRingHom (ZMod 2)) (extendCellVector v) β i.val
      simpa only [Int.coe_castRingHom] using h.symm
  simp only [hm]
  simp only [ringSectorBalance,ringSectorBlock,ringSectorWeight,pairFactor_mod_two,one_mul,
    CharTwo.sub_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun n =>
    (∑ t ∈ range β,dWeight (fun r j => ((extendCellVector v r j : ℤ) : ZMod 2)) (2*n*β+t))+
      ∑ t ∈ range β,dWeight (fun r j => ((extendCellVector v r j : ℤ) : ZMod 2)) ((2*n+1)*β+t)) k,
    sum_pair_blocks]
  have hdim : 2*k*β=2*(k*β) := by ring
  rw [hdim]
  apply sum_dWeight_modTwo
  intro r j hc
  rw [extendCellVector_padding v r j hc,Int.cast_zero]

/-- Row signs make the internal boundary columns an ordinary oriented path. -/
def balanceRowSign {m : ℕ} (ε : Fin m → Bool) (β n : ℕ) : ℤ :=
  ∏ l ∈ range n,pairFactor ε (2*(l+1)*β-1)*pairFactor ε (2*(l+1)*β)

@[simp] theorem balanceRowSign_zero {m : ℕ} (ε : Fin m → Bool) (β : ℕ) : balanceRowSign ε β 0=1 := by
  simp only [balanceRowSign,range_zero,prod_empty]

theorem balanceRowSign_succ {m : ℕ} (ε : Fin m → Bool) (β n : ℕ) :
    balanceRowSign ε β (n+1)=balanceRowSign ε β n*
      pairFactor ε (2*(n+1)*β-1)*pairFactor ε (2*(n+1)*β) := by
  simp only [balanceRowSign,prod_range_succ,mul_assoc]

theorem balanceRowSign_sq {m : ℕ} (ε : Fin m → Bool) (β n : ℕ) : balanceRowSign ε β n^2=1 := by
  rw [balanceRowSign,← Finset.prod_pow]
  simp only [mul_pow,pairFactor_sq,one_mul,prod_const_one]

theorem balanceRowSign_modTwo {m : ℕ} (ε : Fin m → Bool) (β n : ℕ) :
    (balanceRowSign ε β n : ZMod 2)=1 := by
  simp only [balanceRowSign,Int.cast_prod,Int.cast_mul,pairFactor_mod_two,one_mul,prod_const_one]

def cellSectorBalance (R : Type*) [CommRing R] {k β : ℕ}
    (ε : Fin (2*(k*β)) → Bool) (i : ℕ) : CellVector (2*(k*β)-1) R →ₗ[R] R :=
  (sectorBalanceLinear R ε β i).comp (extendCellLinear R (2*(k*β)-1))

@[simp] theorem cellSectorBalance_apply {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (i : ℕ) (v : CellVector (2*(k*β)-1) R) :
    cellSectorBalance R ε i v=ringSectorBalance ε (extendCellVector v) β i := by
  simp only [cellSectorBalance,LinearMap.comp_apply,extendCellLinear_apply,sectorBalanceLinear_apply]

end BaileyKeating.Orthogonal
