import BaileyKeating.OrthogonalBalanceParity

/-! # The signed total balance normalized with integral coefficients -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R]

/-- Division occurs only in explicit even integer coefficients. -/
def normalizedBalanceCoefficient {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (c : ReducedCell (2*(k*β)-1)) : ℤ :=
  (∑ i : Fin k,balanceRowSign ε β i.val * cellSectorBalance ℤ ε i.val (Pi.single c 1))/2

theorem normalizedBalanceCoefficient_twice {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (c : ReducedCell (2*(k*β)-1)) :
    2*normalizedBalanceCoefficient ε c=
      ∑ i : Fin k,balanceRowSign ε β i.val * cellSectorBalance ℤ ε i.val (Pi.single c 1) := by
  unfold normalizedBalanceCoefficient
  have he := weighted_balances_even ε (fun i => balanceRowSign ε β i.val)
    (fun i => balanceRowSign_modTwo ε β i.val) (Pi.single c 1)
  apply Int.mul_ediv_cancel'
  apply even_iff_two_dvd.mp
  simpa only [cellSectorBalance_apply] using he

def normalizedBalanceLinear (R : Type*) [CommRing R] {k β : ℕ} (ε : Fin (2*(k*β)) → Bool) :
    CellVector (2*(k*β)-1) R →ₗ[R] R :=
  ∑ c,(normalizedBalanceCoefficient ε c : R) • LinearMap.proj c

@[simp] theorem normalizedBalanceLinear_apply {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (v : CellVector (2*(k*β)-1) R) :
    normalizedBalanceLinear R ε v=∑ c,(normalizedBalanceCoefficient ε c : R)*v c := by
  simp only [normalizedBalanceLinear,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

theorem cellSectorBalance_intCast {k β : ℕ} (ε : Fin (2*(k*β)) → Bool) (i : ℕ)
    (v : CellVector (2*(k*β)-1) ℤ) :
    cellSectorBalance R ε i (fun c => (v c : R))=(cellSectorBalance ℤ ε i v : R) := by
  rw [cellSectorBalance_apply,cellSectorBalance_apply]
  have hm := extendCellVector_map (Int.castRingHom R) (map_zero _) v
  change extendCellVector (fun c => (v c : R))=(fun r j => ((extendCellVector v r j : ℤ) : R)) at hm
  rw [hm]
  exact ringSectorBalance_map ε (Int.castRingHom R) _ β i

theorem cellSectorBalance_basis {k β : ℕ} (ε : Fin (2*(k*β)) → Bool) (i : ℕ)
    (c : ReducedCell (2*(k*β)-1)) :
    cellSectorBalance R ε i (Pi.single c 1)=(cellSectorBalance ℤ ε i (Pi.single c 1) : R) := by
  classical
  have hv : (fun d => (((Pi.single c (1 : ℤ) : CellVector (2*(k*β)-1) ℤ) d) : R))=
      (Pi.single c (1 : R) : CellVector (2*(k*β)-1) R) := by
    funext d
    by_cases hd : d=c <;> simp [Pi.single_apply,hd]
  rw [← hv]
  exact cellSectorBalance_intCast ε i _

theorem cellSectorBalance_expansion {k β : ℕ} (ε : Fin (2*(k*β)) → Bool) (i : ℕ)
    (v : CellVector (2*(k*β)-1) R) :
    cellSectorBalance R ε i v=
      ∑ c,(cellSectorBalance ℤ ε i (Pi.single c 1) : R)*v c := by
  classical
  have hv : v=∑ c,Pi.single c (v c) := (Finset.univ_sum_single v).symm
  conv_lhs => rw [hv,map_sum]
  apply sum_congr rfl
  intro c _
  have he : (Pi.single c (v c) : CellVector (2*(k*β)-1) R)=
      v c • (Pi.single c (1 : R) : CellVector (2*(k*β)-1) R) := by
    funext d
    by_cases hd : d=c <;> simp [Pi.single_apply,hd]
  rw [he,map_smul,smul_eq_mul,cellSectorBalance_basis,mul_comm]

/-- This identity also holds over the reals, with the same integral coefficients. -/
theorem normalizedBalance_twice {k β : ℕ} (ε : Fin (2*(k*β)) → Bool)
    (v : CellVector (2*(k*β)-1) R) :
    2*normalizedBalanceLinear R ε v=
      ∑ i : Fin k,(balanceRowSign ε β i.val : R)*cellSectorBalance R ε i.val v := by
  simp only [normalizedBalanceLinear_apply,Finset.mul_sum,← mul_assoc]
  have hc (c : ReducedCell (2*(k*β)-1)) :
      (2 : R)*(normalizedBalanceCoefficient ε c : R)=
        ∑ i : Fin k,(balanceRowSign ε β i.val : R)*
          (cellSectorBalance ℤ ε i.val (Pi.single c 1) : R) := by
    have h := congrArg (fun z : ℤ => (z : R)) (normalizedBalanceCoefficient_twice ε c)
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_sum] using h
  simp only [hc,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [cellSectorBalance_expansion,Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  ring
end BaileyKeating.Orthogonal
