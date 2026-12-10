import BaileyKeating.RankTwoOrthogonalPatterns

/-! # The exceptional orthogonal constrained-pattern count

At positive rank the positive-top sector has 2N+1 patterns, and the
negative-top sector has one. This proves the combinatorial calculation
underlying Proposition 5.2. The Haar/count identity identifies this count
with the moment in `momentSO_one_one` in `BaileyKeating.OrthogonalHaarCount`.
-/
noncomputable section
namespace BaileyKeating.Orthogonal

def rankTwoGTMap (N : ℕ) : Set.Icc (-(N : ℤ)) (N : ℤ) ⊕ Unit → GT N 1 1
  | .inl a => ⟨⟨rankTwoGrid N false a.val,Or.inl (rankTwoGrid_rect N false a.val (abs_le.mpr a.property))⟩,
      rankTwoGrid_balanced_plus N a.val⟩
  | .inr _ => ⟨⟨rankTwoGrid N true 0,Or.inr (rankTwoGrid_rect N true 0 (by simp))⟩,by
      rw [balanced_one_one_iff,weight_rankTwoGrid_one,weight_rankTwoGrid_two,mul_zero]⟩

def gtOneOneEquiv (N : ℕ) (hN : 0 < N) :
    Set.Icc (-(N : ℤ)) (N : ℤ) ⊕ Unit ≃ GT N 1 1 := by
  apply Equiv.ofBijective (rankTwoGTMap N)
  have hNZ : 0 < (N : ℤ) := by exact_mod_cast hN
  constructor
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        apply congrArg Sum.inl
        apply Subtype.ext
        have he := congrArg (fun p : GT N 1 1 => p.val.val 0 0) hab
        simpa only [rankTwoGTMap,rankTwoGrid,and_self,if_true] using he
      | inr b =>
        have he := congrArg (fun p : GT N 1 1 => p.val.val 2 1) hab
        change (N : ℤ)=-(N : ℤ) at he
        omega
    | inr a =>
      cases b with
      | inl b =>
        have he := congrArg (fun p : GT N 1 1 => p.val.val 2 1) hab
        change -(N : ℤ)=(N : ℤ) at he
        omega
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)
  · intro p
    rcases p.val.property with hp | hp
    · refine ⟨.inl ⟨p.val.val 0 0,abs_le.mp (hp.abs_bound 0 0)⟩,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (rankTwoPattern_eq_grid hp).symm
    · have hgrid := rankTwoPattern_eq_grid hp
      have hb := p.property
      rw [hgrid] at hb
      have ha0 := (rankTwoGrid_balanced_minus N hN _).mp hb
      refine ⟨.inr (),?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (hgrid.trans (congrArg (rankTwoGrid N true) ha0)).symm

theorem card_gt_one_one (N : ℕ) (hN : 0 < N) : Nat.card (GT N 1 1)=2*(N+1) := by
  rw [← Nat.card_congr (gtOneOneEquiv N hN),Nat.card_sum,Nat.card_eq_fintype_card,
    Fintype.card_Icc,Int.card_Icc,Nat.card_unique]
  omega

end BaileyKeating.Orthogonal
