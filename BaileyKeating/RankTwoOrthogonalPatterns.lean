import BaileyKeating.OrthogonalWeights
import BaileyKeating.OrthogonalPatternCorrespondence

/-! # The actual three-row patterns in the orthogonal exceptional case -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

def rankTwoGrid (N : ℕ) (s : Bool) (a : ℤ) : SignedGrid := fun r j =>
  if r=0 ∧ j=0 then a else if (r=1 ∨ r=2) ∧ j=0 then N else
    if r=2 ∧ j=1 then (if s then -(N : ℤ) else N) else 0

theorem rankTwoGrid_padding (N : ℕ) (s : Bool) (a : ℤ) (r j : ℕ)
    (hc : ¬ FullCell 3 r j) : rankTwoGrid N s a r j=0 := by
  have h0 : ¬ (r=0 ∧ j=0) := by intro h; apply hc; rcases h with ⟨rfl,rfl⟩; constructor <;> omega
  have h1 : ¬ ((r=1 ∨ r=2) ∧ j=0) := by
    rintro ⟨hr,rfl⟩
    apply hc
    rcases hr with rfl | rfl <;> constructor <;> omega
  have h2 : ¬ (r=2 ∧ j=1) := by intro h; apply hc; rcases h with ⟨rfl,rfl⟩; constructor <;> omega
  simp only [rankTwoGrid,if_neg h0,if_neg h1,if_neg h2]

theorem rankTwoGrid_rect (N : ℕ) (s : Bool) (a : ℤ) (ha : |a| ≤ (N : ℤ)) :
    RectPattern 2 N s (rankTwoGrid N s a) := by
  have han : a.natAbs ≤ N := by
    have he : (a.natAbs : ℤ) ≤ (N : ℤ) := by simpa only [Int.natCast_natAbs] using ha
    exact Nat.cast_le.mp he
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro r j hc
    simp only [magnitude,rankTwoGrid_padding N s a r j hc,Int.natAbs_zero]
  · intro r j hr hj
    have hj0 : j=0 := by omega
    subst j
    have hr2 : r < 2 := by omega
    interval_cases r <;> simp [magnitude,rankTwoGrid,han]
  · intro r j hr hj
    have hr1 : r=1 := by omega
    have hj0 : j=0 := by omega
    subst r
    subst j
    cases s <;> simp [magnitude,rankTwoGrid]
  · intro r j hc hs
    have hr : r < 3 := hc.1
    have hj : 2*j ≤ r := hc.2
    have he : (r=1 ∧ j=0) ∨ (r=2 ∧ j=0) := by omega
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rankTwoGrid]
  · intro j hj
    interval_cases j <;> cases s <;> simp [rankTwoGrid]

theorem rankTwoPattern_middle {N : ℕ} {s : Bool} {x : SignedGrid} (hx : RectPattern 2 N s x) :
    x 1 0=(N : ℤ) := by
  have hsource := hx.toPattern.toSourcePattern
  have hup := hsource.up 1 0 (by norm_num) (by norm_num)
  have hlow := hsource.starter_below 1 (by norm_num) (by norm_num)
  have ht0 := hx.top 0 (by norm_num)
  have ht1 := hx.top 1 (by norm_num)
  norm_num at ht0 ht1 hlow
  rw [ht0] at hup
  rw [ht1] at hlow
  have hN : 0 ≤ (N : ℤ) := Nat.cast_nonneg N
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true,abs_neg,abs_of_nonneg hN] at hlow <;>
    exact le_antisymm hup hlow

theorem rankTwoPattern_eq_grid {N : ℕ} {s : Bool} {x : SignedGrid} (hx : RectPattern 2 N s x) :
    x=rankTwoGrid N s (x 0 0) := by
  funext r j
  by_cases hc : FullCell 3 r j
  · have hr : r < 3 := hc.1
    have hj : 2*j ≤ r := hc.2
    have he : (r=0 ∧ j=0) ∨ (r=1 ∧ j=0) ∨ (r=2 ∧ j=0) ∨ (r=2 ∧ j=1) := by omega
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [rankTwoGrid]
    · simpa only [rankTwoGrid,one_ne_zero,and_false,if_false,true_or,and_self,if_true] using
        rankTwoPattern_middle hx
    · simpa [rankTwoGrid] using hx.top 0 (by norm_num)
    · cases s <;> simpa [rankTwoGrid] using hx.top 1 (by norm_num)
  · rw [hx.toPattern.padding r j hc,rankTwoGrid_padding N s (x 0 0) r j hc]

theorem weight_rankTwoGrid_one (N : ℕ) (s : Bool) (a : ℤ) : weight (rankTwoGrid N s a) 1=a := by
  simp [weight,starter,rowAbsSum,rankTwoGrid,sourceSign_mul_abs]

theorem weight_rankTwoGrid_two (N : ℕ) (s : Bool) (a : ℤ) :
    weight (rankTwoGrid N s a) 2=sourceSign (if s then -(N : ℤ) else N)*a := by
  have hN : |(N : ℤ)|=(N : ℤ) := abs_of_nonneg (Nat.cast_nonneg N)
  have hr : (N : ℤ)+(N : ℤ)-2*(N : ℤ)+|a|=|a| := by ring
  cases s <;> simp [weight,starter,rowAbsSum,rankTwoGrid,Finset.sum_range_succ,hN]
  all_goals rw [mul_assoc,hr,sourceSign_mul_abs]

theorem balanced_one_one_iff (x : SignedGrid) : Balanced 1 1 x ↔ weight x 1=weight x 2 := by
  simp [Balanced,block]

theorem rankTwoGrid_balanced_plus (N : ℕ) (a : ℤ) : Balanced 1 1 (rankTwoGrid N false a) := by
  rw [balanced_one_one_iff,weight_rankTwoGrid_one,weight_rankTwoGrid_two]
  simp [sourceSign]

theorem rankTwoGrid_balanced_minus (N : ℕ) (hN : 0 < N) (a : ℤ) :
    Balanced 1 1 (rankTwoGrid N true a) ↔ a=0 := by
  rw [balanced_one_one_iff,weight_rankTwoGrid_one,weight_rankTwoGrid_two]
  have hNZ : 0 < (N : ℤ) := by exact_mod_cast hN
  simp only [sourceSign,if_true,neg_nonneg,not_le_of_gt hNZ,if_false,neg_one_mul]
  omega

end BaileyKeating.Orthogonal
