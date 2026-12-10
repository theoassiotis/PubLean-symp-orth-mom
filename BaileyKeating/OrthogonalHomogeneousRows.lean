import BaileyKeating.OrthogonalFreeRegionLattice
import BaileyKeating.SourceIntegralMatrix
import BaileyKeating.FiniteReducedInequalities
import BaileyKeating.IntegralHalfspaceEhrhart

/-! # Integral homogeneous halfspaces for the actual orthogonal reduced arrays

All reduced coordinates are retained here. Balance equations are two weak
inequalities, so this Ehrhart construction also covers degenerate sectors
and the exceptional parameter pair without choosing pivots.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset Ehrhart
variable {k β : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev HomogeneousCell (k β : ℕ) := Option (ReducedCell (2*(k*β)-1))

def heightRow : HomogeneousCell k β → ℤ := Pi.single none 1

def coordinateRow (c : ReducedCell (2*(k*β)-1)) : HomogeneousCell k β → ℤ := Pi.single (some c) 1

@[simp] theorem heightRow_apply (x : HomogeneousCell k β → ℝ) :
    integerLinearForm heightRow x=x none := by
  simp [integerLinearForm_apply,heightRow]

@[simp] theorem coordinateRow_apply (c : ReducedCell (2*(k*β)-1)) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (coordinateRow c) x=x (some c) := by
  simp [integerLinearForm_apply,coordinateRow,Pi.single_apply]

def entryRow (r j : ℕ) : HomogeneousCell k β → ℤ :=
  if hc : FreeCell (2*(k*β)-1) r j then coordinateRow (reducedCellOfFree hc) else 0

theorem entryRow_apply (r j : ℕ) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (entryRow r j) x=extendCellVector (fun c => x (some c)) r j := by
  unfold entryRow extendCellVector
  split_ifs with hc
  · exact coordinateRow_apply _ x
  · simp only [integerLinearForm_apply,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero]

def starterRow (i : Fin (2*(k*β))) : HomogeneousCell k β → ℤ :=
  if i.val+1=2*(k*β) then heightRow else entryRow (2*i.val) (i.val-shift (2*(k*β)-1) (2*i.val))

theorem starterRow_apply (i : Fin (2*(k*β))) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (starterRow i) x=
      realReducedStarter (x none) (extendCellVector (fun c => x (some c))) i := by
  unfold starterRow realReducedStarter
  split_ifs
  · exact heightRow_apply x
  · exact entryRow_apply _ _ x

def balanceRow (ε : Fin (2*(k*β)) → Bool) (i : Fin k) : HomogeneousCell k β → ℤ
  | none => 0
  | some c => cellSectorBalance ℤ ε i.val (Pi.single c 1)

theorem balanceRow_apply (ε : Fin (2*(k*β)) → Bool) (i : Fin k) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (balanceRow ε i) x=cellSectorBalance ℝ ε i.val (fun c => x (some c)) := by
  have he := linearMap_pi_basis_sum (cellSectorBalance ℝ ε i.val) (fun c => x (some c))
  rw [integerLinearForm_apply,Fintype.sum_option]
  simp only [balanceRow,Int.cast_zero,zero_mul,zero_add]
  rw [he]
  apply Finset.sum_congr rfl
  intro c _
  have hm := cellSectorBalance_intCast (R := ℝ) ε i.val (Pi.single c 1)
  have hs : (fun d : ReducedCell (2*(k*β)-1) => ((Pi.single c (1 : ℤ) : CellVector _ ℤ) d : ℝ))=
      Pi.single c 1 := by
    funext d
    by_cases hd : d=c <;> simp [Pi.single_apply,hd]
  rw [hs] at hm
  rw [hm,smul_eq_mul,mul_comm]

abbrev WeakRowIndex (k β : ℕ) := Option
  ((ReducedCell (2*(k*β)-1) × Bool) ⊕
    ((ReducedCell (2*(k*β)-1) × ReducedCell (2*(k*β)-1)) ⊕ (Fin k × Bool)))

def weakRow (ε : Fin (2*(k*β)) → Bool) : WeakRowIndex k β → HomogeneousCell k β → ℤ
  | none => heightRow
  | some (.inl (c,b)) => if b then heightRow-coordinateRow c else coordinateRow c
  | some (.inr (.inl (a,b))) => if reducedPrecedence a b then coordinateRow b-coordinateRow a else 0
  | some (.inr (.inr (i,b))) => if b then balanceRow ε i else -balanceRow ε i

theorem integerLinearForm_sub (a b : HomogeneousCell k β → ℤ) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (a-b) x=integerLinearForm a x-integerLinearForm b x := by
  simp only [integerLinearForm_apply,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem integerLinearForm_neg (a : HomogeneousCell k β → ℤ) (x : HomogeneousCell k β → ℝ) :
    integerLinearForm (-a) x= -integerLinearForm a x := by
  simp only [integerLinearForm_apply,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

def weakHomogeneousCone (ε : Fin (2*(k*β)) → Bool) : PointedCone ℝ (HomogeneousCell k β → ℝ) :=
  Finset.univ.inf (fun r => linearHalfspaceCone (integerLinearForm (weakRow ε r)))

theorem mem_weakHomogeneousCone (ε : Fin (2*(k*β)) → Bool) (x : HomogeneousCell k β → ℝ) :
    x∈weakHomogeneousCone ε ↔
      0≤x none ∧ RealReducedPattern (2*(k*β)-1) (x none) (extendCellVector (fun c => x (some c))) ∧
      RealReducedSectorBalanced k β ε (extendCellVector (fun c => x (some c))) := by
  simp only [weakHomogeneousCone,Submodule.mem_finsetInf,Finset.mem_univ,forall_true_left]
  change (∀ r : WeakRowIndex k β,0≤ integerLinearForm (weakRow ε r) x) ↔ _
  constructor
  · intro hx
    have hheight : 0≤x none := by simpa only [weakRow,heightRow_apply] using hx none
    refine ⟨hheight,(realReducedPattern_finite_iff _ _ hheight _).mpr ⟨?_,?_⟩,?_⟩
    · intro c
      have hl := hx (some (.inl (c,false)))
      have hu := hx (some (.inl (c,true)))
      simp only [weakRow,Bool.false_eq_true,if_false,if_true,coordinateRow_apply,integerLinearForm_sub,heightRow_apply] at hl hu
      exact ⟨hl,sub_nonneg.mp hu⟩
    · intro a b hab
      have h := hx (some (.inr (.inl (a,b))))
      simpa only [weakRow,if_pos hab,integerLinearForm_sub,coordinateRow_apply,sub_nonneg] using h
    · apply (ringSectorBalanced_real_iff k β ε _).mp
      intro i
      have hp := hx (some (.inr (.inr (i,true))))
      have hn := hx (some (.inr (.inr (i,false))))
      simp only [weakRow,Bool.false_eq_true,if_true,if_false,integerLinearForm_neg,balanceRow_apply,neg_nonneg] at hp hn
      simpa only [cellSectorBalance_apply] using le_antisymm hn hp
  · rintro ⟨hheight,hp,hb⟩ r
    have hf := (realReducedPattern_finite_iff _ _ hheight _).mp hp
    cases r with
    | none => simpa only [weakRow,heightRow_apply] using hheight
    | some r =>
      rcases r with ⟨c,b⟩ | (⟨a,b⟩ | ⟨i,b⟩)
      · cases b <;> simp only [weakRow,Bool.false_eq_true,if_false,if_true,coordinateRow_apply,integerLinearForm_sub,heightRow_apply]
        · exact (hf.1 c).1
        · exact sub_nonneg.mpr (hf.1 c).2
      · by_cases hab : reducedPrecedence a b
        · simp only [weakRow,if_pos hab,integerLinearForm_sub,coordinateRow_apply]
          exact sub_nonneg.mpr (hf.2 a b hab)
        · simp only [weakRow,if_neg hab,integerLinearForm_apply,Pi.zero_apply,Int.cast_zero,zero_mul,
            Finset.sum_const_zero,le_refl]
      · have hz := (ringSectorBalanced_real_iff k β ε _).mpr hb i
        rw [← cellSectorBalance_apply] at hz
        cases b <;> simp only [weakRow,Bool.false_eq_true,if_false,if_true,integerLinearForm_neg,balanceRow_apply,hz,neg_zero,le_refl]

end BaileyKeating.Orthogonal
