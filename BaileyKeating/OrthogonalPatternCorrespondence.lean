import BaileyKeating.OrthogonalPatterns

/-! # Agreement with the paper's signed orthogonal pattern inequalities

Magnitude interlacing is equivalent to signed interlacing together with
the two absolute-value bounds on each odd starter. This verifies the
integer-pattern representation against Definition 2.5.
-/
namespace BaileyKeating.Orthogonal

theorem magnitude_le_iff (x : SignedGrid) (r j s l : ℕ) :
    magnitude x r j ≤ magnitude x s l ↔ |x r j| ≤ |x s l| := by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact (Nat.cast_le (α := ℤ)).symm

structure SourcePattern (m : ℕ) (x : SignedGrid) : Prop where
  padding : ∀ r j, ¬ FullCell (2*m-1) r j → x r j=0
  nonnegative : ∀ r j, FullCell (2*m-1) r j → r ≠ 2*j → 0 ≤ x r j
  up : ∀ r j, r+1 < 2*m-1 → 2*j ≤ r → x r j ≤ x (r+1) j
  down : ∀ r j, r+1 < 2*m-1 → 2*(j+1) ≤ r+1 → x (r+1) (j+1) ≤ x r j
  starter_above : ∀ i, i+1 < m → |x (2*i) i| ≤ x (2*i+1) i
  starter_below : ∀ i, 0 < i → i < m → |x (2*i) i| ≤ x (2*i-1) (i-1)

theorem Pattern.toSourcePattern {m : ℕ} {x : SignedGrid} (hx : Pattern m x) : SourcePattern m x := by
  refine ⟨hx.padding,hx.nonnegative,?_,?_,?_,?_⟩
  · intro r j hr hj
    have hn := hx.nonnegative (r+1) j ⟨hr,by omega⟩ (by omega)
    have he := (magnitude_le_iff x r j (r+1) j).mp (hx.interlacing.up r j hr hj)
    rw [abs_of_nonneg hn] at he
    exact (le_abs_self _).trans he
  · intro r j hr hj
    have hn := hx.nonnegative r j ⟨by omega,by omega⟩ (by omega)
    have he := (magnitude_le_iff x (r+1) (j+1) r j).mp (hx.interlacing.down r j hr hj)
    rw [abs_of_nonneg hn] at he
    exact (le_abs_self _).trans he
  · intro i hi
    have hn := hx.nonnegative (2*i+1) i ⟨by omega,by omega⟩ (by omega)
    have he := (magnitude_le_iff x (2*i) i (2*i+1) i).mp
      (hx.interlacing.up (2*i) i (by omega) (by omega))
    rwa [abs_of_nonneg hn] at he
  · intro i hi him
    have hn := hx.nonnegative (2*i-1) (i-1) ⟨by omega,by omega⟩ (by omega)
    have he := hx.interlacing.down (2*i-1) (i-1) (by omega) (by omega)
    rw [show 2*i-1+1=2*i by omega,show i-1+1=i by omega] at he
    have he' := (magnitude_le_iff x (2*i) i (2*i-1) (i-1)).mp he
    rwa [abs_of_nonneg hn] at he'

theorem SourcePattern.toPattern {m : ℕ} {x : SignedGrid} (hx : SourcePattern m x) : Pattern m x := by
  refine ⟨⟨?_,?_,?_⟩,hx.nonnegative⟩
  · intro r j hc
    simp only [magnitude,hx.padding r j hc,Int.natAbs_zero]
  · intro r j hr hj
    apply (magnitude_le_iff x r j (r+1) j).mpr
    have hn := hx.nonnegative (r+1) j ⟨hr,by omega⟩ (by omega)
    rw [abs_of_nonneg hn]
    by_cases hs : r=2*j
    · subst r
      exact hx.starter_above j (by omega)
    · rw [abs_of_nonneg (hx.nonnegative r j ⟨by omega,hj⟩ hs)]
      exact hx.up r j hr hj
  · intro r j hr hj
    apply (magnitude_le_iff x (r+1) (j+1) r j).mpr
    have hn := hx.nonnegative r j ⟨by omega,by omega⟩ (by omega)
    rw [abs_of_nonneg hn]
    by_cases hs : r+1=2*(j+1)
    · have he := hx.starter_below (j+1) (by omega) (by omega)
      rw [show 2*(j+1)=r+1 by omega] at he
      simpa only [Nat.add_sub_cancel] using he
    · rw [abs_of_nonneg (hx.nonnegative (r+1) (j+1) ⟨hr,hj⟩ hs)]
      exact hx.down r j hr hj

theorem pattern_iff_sourcePattern (m : ℕ) (x : SignedGrid) : Pattern m x ↔ SourcePattern m x :=
  ⟨Pattern.toSourcePattern,SourcePattern.toPattern⟩

theorem SourcePattern.row_decreasing {m : ℕ} {x : SignedGrid} (hx : SourcePattern m x)
    {r j : ℕ} (hr : r < 2*m-1) (hj : 2*(j+1) ≤ r) : x r (j+1) ≤ x r j := by
  by_cases ht : r+1 < 2*m-1
  · exact (hx.up r (j+1) ht hj).trans (hx.down r j ht (by omega))
  · have hp : 0 < r := by omega
    have he := (hx.down (r-1) j (by omega) (by omega)).trans
      (hx.up (r-1) j (by omega) (by omega))
    simpa only [Nat.sub_add_cancel hp] using he

end BaileyKeating.Orthogonal
