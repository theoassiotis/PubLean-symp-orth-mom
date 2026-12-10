import BaileyKeating.OrthogonalReducedRegionDilation

/-! # A source-facing counterexample to the printed fixed pivot projection

At N=1,k=1,beta=2, signs (+,+,+,-), the final reduced entry can be either
zero or one with all retained entries fixed. Both arrays obey the actual
source constraints. A corrected chart must retain that final entry.
-/
noncomputable section
namespace BaileyKeating.Orthogonal

def pivotCounterexampleSigns : Fin 4 → Bool := fun i => decide (i.val=3)

def pivotCounterexampleGrid (a : ℕ) : Grid := fun r j =>
  if j=0 then if r=1 ∨ r=2 ∨ r=3 then 1 else if r=4 then a else 0 else 0

theorem pivotCounterexample_pattern (a : ℕ) (ha : a≤1) : ReducedPattern 3 1 (pivotCounterexampleGrid a) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r j hc
    by_cases hj : j=0
    · subst j
      have hr : ¬(r=1 ∨ r=2 ∨ r=3) := by
        intro h
        rcases h with h | h | h <;> subst r <;> norm_num [FreeCell] at hc
      have hr4 : r≠4 := by intro h; subst r; norm_num [FreeCell] at hc
      simp only [pivotCounterexampleGrid,ite_true,if_neg hr,if_neg hr4]
    · simp only [pivotCounterexampleGrid,if_neg hj]
  · intro r j
    unfold pivotCounterexampleGrid
    split_ifs <;> omega
  · intro r j hr hj
    have hrr : r≤1 := by omega
    have hjj : j=0 := by omega
    subst j
    interval_cases r <;> norm_num [pivotCounterexampleGrid]
  · intro r j hr hj
    have hrr : r=1 := by omega
    have hjj : j=0 := by omega
    subst r; subst j
    norm_num [pivotCounterexampleGrid]
  · intro r j hr hj
    have hrr : r≤1 := by omega
    have hjj : j=0 := by omega
    subst j
    interval_cases r
    · simpa [pivotCounterexampleGrid,mirror] using ha
    · norm_num [pivotCounterexampleGrid,mirror]
  · intro r j hr hj
    have hrr : r=1 := by omega
    have hjj : j=0 := by omega
    subst r; subst j
    norm_num [pivotCounterexampleGrid,mirror]

theorem pivotCounterexample_signs (a : ℕ) : ReducedSectorSigns 1 pivotCounterexampleSigns (pivotCounterexampleGrid a) := by
  intro i hi
  fin_cases i <;> norm_num [pivotCounterexampleSigns] at hi
  norm_num [reducedStarter]

theorem pivotCounterexample_balanced (a : ℕ) :
    ReducedSectorBalanced 1 2 pivotCounterexampleSigns (pivotCounterexampleGrid a) := by
  intro i
  fin_cases i
  norm_num [reducedSectorBlock,Finset.sum_range_succ,reducedSectorWeight,sectorSign,previousSectorSign,
    pivotCounterexampleSigns,rowSum,pivotCounterexampleGrid]
  ring

def pivotCounterexample (a : ℕ) (ha : a≤1) : ReducedSector 1 1 2 pivotCounterexampleSigns :=
  ⟨pivotCounterexampleGrid a,pivotCounterexample_pattern a ha,pivotCounterexample_signs a,
    pivotCounterexample_balanced a⟩

/-- The retained coordinates in the printed k=1,beta=2 projection are precisely those off the final row. -/
def printedCounterexampleProjection (y : ReducedSector 1 1 2 pivotCounterexampleSigns) :
    {c : ReducedCell 3 // c.val.1.val≠4} → ℕ :=
  fun c => y.val c.val.val.1.val c.val.val.2.val

/-- Both witnesses are actual reduced source arrays, not merely unconstrained solutions of the linear equation. -/
theorem printedCounterexampleProjection_not_injective :
    ¬Function.Injective printedCounterexampleProjection := by
  intro hinj
  have hp : printedCounterexampleProjection (pivotCounterexample 0 (by omega))=
      printedCounterexampleProjection (pivotCounterexample 1 (by omega)) := by
    funext c
    simp only [printedCounterexampleProjection,pivotCounterexample,pivotCounterexampleGrid,if_neg c.property]
  have h := hinj hp
  have he := congrArg (fun y : ReducedSector 1 1 2 pivotCounterexampleSigns => y.val 4 0) h
  norm_num [pivotCounterexample,pivotCounterexampleGrid] at he
end BaileyKeating.Orthogonal
