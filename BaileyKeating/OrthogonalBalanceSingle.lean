import BaileyKeating.OrthogonalBalanceLinear

/-! # Exact effects of single odd-row and boundary coordinates -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
variable {R : Type*} [CommRing R]

theorem dWeight_single_odd (n j : ℕ) (hn : 0<n) (z : R) :
    dWeight (arraySingle (2*n-1) 0 z) j=if j=n then -2*z else 0 := by
  simp only [dWeight,arrayRow_single]
  have h₁ : ¬(2*j+1=2*n-1+1 ∧ 0<(2*j+1+1)/2) := by omega
  have h₃ : ¬(2*j-1=2*n-1+1 ∧ 0<(2*j-1+1)/2) := by omega
  rw [if_neg h₁,if_neg h₃]
  by_cases hj : j=n
  · subst j
    rw [if_pos ⟨by omega,by omega⟩,if_pos rfl]
    ring
  · rw [if_neg (by intro h; omega),if_neg hj]
    ring

theorem dWeight_single_even (n j : ℕ) (z : R) :
    dWeight (arraySingle (2*n) 0 z) j=
      (if j=n then z else 0)+(if j=n+1 then z else 0) := by
  simp only [dWeight,arrayRow_single]
  have h₂ : ¬(2*j=2*n+1 ∧ 0<(2*j+1)/2) := by omega
  rw [if_neg h₂,mul_zero,sub_zero]
  have h₁ : (2*j+1=2*n+1 ∧ 0<(2*j+1+1)/2) ↔ j=n := by omega
  have h₃ : (2*j-1=2*n+1 ∧ 0<(2*j-1+1)/2) ↔ j=n+1 := by omega
  simp only [h₁,h₃]

theorem sum_range_hit (a β n : ℕ) (z : R) :
    (∑ t ∈ range β,if a+t=n then z else 0)=if a≤n ∧ n<a+β then z else 0 := by
  by_cases h : a≤n ∧ n<a+β
  · rw [if_pos h]
    have ht : n-a∈range β := mem_range.mpr (by omega)
    rw [sum_eq_single (n-a)]
    · rw [if_pos (by omega)]
    · intro t _ hne
      rw [if_neg (by omega)]
    · exact fun hn => False.elim (hn ht)
  · rw [if_neg h]
    apply sum_eq_zero
    intro t ht
    rw [if_neg]
    intro he
    have := mem_range.mp ht
    exact h (by omega)

theorem ringSectorBlock_single_odd {m : ℕ} (ε : Fin m → Bool) (n : ℕ) (hn : 0<n)
    (a β : ℕ) (z : R) :
    ringSectorBlock ε (arraySingle (2*n-1) 0 z) a β=
      if a≤n ∧ n<a+β then -2*(pairFactor ε n : R)*z else 0 := by
  unfold ringSectorBlock ringSectorWeight
  simp only [dWeight_single_odd n _ hn]
  have he (t : ℕ) : (pairFactor ε (a+t) : R)*(if a+t=n then -2*z else 0)=
      if a+t=n then -2*(pairFactor ε n : R)*z else 0 := by
    split_ifs with h
    · rw [h]; ring
    · exact mul_zero _
  simp only [he,sum_range_hit]

theorem ringSectorBlock_single_even {m : ℕ} (ε : Fin m → Bool) (n a β : ℕ) (z : R) :
    ringSectorBlock ε (arraySingle (2*n) 0 z) a β=
      (if a≤n ∧ n<a+β then (pairFactor ε n : R)*z else 0)+
      (if a≤n+1 ∧ n+1<a+β then (pairFactor ε (n+1) : R)*z else 0) := by
  unfold ringSectorBlock ringSectorWeight
  simp only [dWeight_single_even,mul_add,sum_add_distrib]
  have he (n t : ℕ) : (pairFactor ε (a+t) : R)*(if a+t=n then z else 0)=
      if a+t=n then (pairFactor ε n : R)*z else 0 := by
    split_ifs with h
    · rw [h]
    · exact mul_zero _
  simp only [he,sum_range_hit]

/-- The two weights on an internal boundary belong to its adjacent equations. -/
theorem boundary_weight_membership (β n i : ℕ) (hβ : 0<β) (hn : 0<n) :
    (¬(2*i*β≤2*n*β-1 ∧ 2*n*β-1<2*i*β+β)) ∧
    (((2*i+1)*β≤2*n*β-1 ∧ 2*n*β-1<(2*i+1)*β+β) ↔ i+1=n) ∧
    ((2*i*β≤2*n*β ∧ 2*n*β<2*i*β+β) ↔ i=n) ∧
    ¬((2*i+1)*β≤2*n*β ∧ 2*n*β<(2*i+1)*β+β) := by
  have hp : 0 < 2*n*β := by positivity
  have hs : 2*n*β-1+1=2*n*β := by omega
  have hle (a b : ℕ) : a*β≤b*β ↔ a≤b :=
    ⟨fun h => Nat.le_of_mul_le_mul_right h hβ,fun h => Nat.mul_le_mul_right β h⟩
  have hlt (a b : ℕ) : a*β<b*β ↔ a<b :=
    ⟨Nat.lt_of_mul_lt_mul_right,fun h => Nat.mul_lt_mul_of_pos_right h hβ⟩
  have hlo (a : ℕ) : a*β≤2*n*β-1 ↔ a<2*n := by
    constructor
    · intro h
      apply (hlt a (2*n)).mp
      omega
    · intro h
      have := (hlt a (2*n)).mpr h
      omega
  have hhi (a : ℕ) : 2*n*β-1<a*β ↔ 2*n≤a := by
    constructor
    · intro h
      apply (hle (2*n) a).mp
      omega
    · intro h
      have := (hle (2*n) a).mpr h
      omega
  rw [show 2*i*β+β=(2*i+1)*β by ring,
    show (2*i+1)*β+β=(2*i+2)*β by ring]
  simp only [hlo,hhi,hle,hlt]
  omega

theorem ringSectorBalance_boundary_single {m : ℕ} (ε : Fin m → Bool) (β n i : ℕ)
    (hβ : 0<β) (hn : 0<n) (z : R) :
    ringSectorBalance ε (arraySingle (4*n*β-2) 0 z) β i=
      (if i=n then (pairFactor ε (2*n*β) : R)*z else 0)-
      (if i+1=n then (pairFactor ε (2*n*β-1) : R)*z else 0) := by
  have hp : 0<2*n*β := by positivity
  have hr : 4*n*β-2=2*(2*n*β-1) := by
    have hs : 2*(2*n*β)=4*n*β := by ring
    omega
  rw [ringSectorBalance,hr,ringSectorBlock_single_even,ringSectorBlock_single_even,
    show 2*n*β-1+1=2*n*β by omega]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := boundary_weight_membership β n i hβ hn
  simp only [h₁,h₂,h₃,h₄,if_false,zero_add,add_zero]

/-- The row-one anchor lies only in the first balance equation. -/
theorem anchor_weight_membership (β i : ℕ) (hβ : 0<β) :
    ((2*i*β≤1 ∧ 1<2*i*β+β) ↔ i=0 ∧ β≠1) ∧
    (((2*i+1)*β≤1 ∧ 1<(2*i+1)*β+β) ↔ i=0 ∧ β=1) := by
  have hpos (h : 0 < i) : 2≤2*i*β := by nlinarith
  have hex : (2*i+1)*β=2*i*β+β := by ring
  constructor
  · by_cases hi : i=0
    · subst i; simp; omega
    · have h := hpos (by omega)
      constructor
      · intro h'; omega
      · intro h'; exact False.elim (hi h'.1)
  · by_cases hi : i=0
    · subst i; simp; omega
    · have h := hpos (by omega)
      constructor
      · intro h'; omega
      · intro h'; exact False.elim (hi h'.1)

def anchorUnit {m : ℕ} (ε : Fin m → Bool) (β : ℕ) : ℤ :=
  if β=1 then pairFactor ε 1 else -pairFactor ε 1

theorem anchorUnit_sq {m : ℕ} (ε : Fin m → Bool) (β : ℕ) : anchorUnit ε β^2=1 := by
  unfold anchorUnit
  split_ifs <;> simpa only [neg_sq] using pairFactor_sq ε 1

theorem ringSectorBalance_anchor_single {m : ℕ} (ε : Fin m → Bool) (β i : ℕ)
    (hβ : 0<β) (z : R) :
    ringSectorBalance ε (arraySingle 1 0 z) β i=
      if i=0 then 2*(anchorUnit ε β : R)*z else 0 := by
  rw [ringSectorBalance]
  rw [ringSectorBlock_single_odd ε 1 (by omega),ringSectorBlock_single_odd ε 1 (by omega)]
  obtain ⟨h₁,h₂⟩ := anchor_weight_membership β i hβ
  simp only [h₁,h₂]
  by_cases hi : i=0 <;> by_cases hb : β=1 <;> simp [hi,hb,anchorUnit]
end BaileyKeating.Orthogonal
