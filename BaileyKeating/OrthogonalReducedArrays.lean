import BaileyKeating.OrthogonalReducedWeights
import BaileyKeating.OrthogonalHaarCount

/-! # The exact sign-labelled orthogonal reduced-array bijection

Balance is kept in its uniform source block order. Every removed constant
cancels, and negative starters remain strictly positive in magnitude.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

theorem weight_eq_sectorWeight_of_profile {m N : ℕ} (p : RectangularPatterns m N)
    (ε : Fin m → Bool) (hp : signProfile p=ε) (i : Fin m) :
    weight p.val (i.val+1)=sectorWeight ε (magnitude p.val) i := by
  have hc : sourceSign (starter p.val (i.val+1))=sectorSign ε i := by
    have h := sourceSign_eq_profile p i
    rw [congrFun hp i] at h
    exact h
  have hb : sourceSign (starter p.val i.val)=previousSectorSign ε i := by
    by_cases hi : i.val=0
    · rw [previousSectorSign,dif_pos hi,hi,starter_zero,sourceSign_zero]
    · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
      have hj : j.val+1=i.val := by dsimp [j]; omega
      have h := sourceSign_eq_profile p j
      rw [congrFun hp j,hj] at h
      simpa only [previousSectorSign,dif_neg hi,sectorSign,j] using h
  rw [weight,Nat.add_sub_cancel,hc,hb]
  simp only [rowAbsSum_eq_unsignedRowSum,sectorWeight]

theorem balanced_iff_reducedSectorBalanced {N k β : ℕ}
    (p : RectangularPatterns (2*(k*β)) N) (ε : Fin (2*(k*β)) → Bool) (y : Grid)
    (hw : ∀ i : Fin (2*(k*β)),weight p.val (i.val+1)=reducedSectorWeight ε y i) :
    Balanced k β p.val ↔ ReducedSectorBalanced k β ε y := by
  have he (a : ℕ) (ha : a+β≤2*(k*β)) : block p.val a β=reducedSectorBlock ε y a β := by
    unfold block reducedSectorBlock
    apply sum_congr rfl
    intro t ht
    have hl : a+t<2*(k*β) := by have := mem_range.mp ht; omega
    rw [dif_pos hl]
    exact hw ⟨a+t,hl⟩
  have hlo (i : Fin k) : 2*i.val*β+β≤2*(k*β) := by
    have h := BaileyKeating.block_end_le (β := β) i.isLt
    simp only [Nat.add_mul] at h
    omega
  simp only [Balanced,ReducedSectorBalanced,he _ (hlo _),
    he _ (BaileyKeating.block_end_le (β := β) (Fin.isLt _))]

abbrev ReducedSector (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :=
  {y : Grid // ReducedPattern (2*(k*β)-1) N y ∧ ReducedSectorSigns N ε y ∧
    ReducedSectorBalanced k β ε y}

def reduceRectangular {m N : ℕ} (p : RectangularPatterns m N) : Grid :=
  (magnitudeReducedEquiv m N ⟨magnitude p.val,magnitudePattern p⟩).val

theorem reduceRectangular_valid {m N : ℕ} (p : RectangularPatterns m N) :
    ReducedPattern (m-1) N (reduceRectangular p) :=
  (magnitudeReducedEquiv m N ⟨magnitude p.val,magnitudePattern p⟩).property

theorem restoreMagnitude_reduceRectangular {m N : ℕ} (p : RectangularPatterns m N) :
    restoreMagnitude m N (reduceRectangular p)=magnitude p.val :=
  congrArg Subtype.val ((magnitudeReducedEquiv m N).symm_apply_apply ⟨_,magnitudePattern p⟩)

theorem reduceRectangular_signs {m N : ℕ} (p : RectangularPatterns m N)
    (ε : Fin m → Bool) (hp : signProfile p=ε) :
    ReducedSectorSigns N ε (reduceRectangular p) := by
  intro i hi
  rw [← restoreMagnitude_starter,restoreMagnitude_reduceRectangular]
  exact profile_negative_magnitude p i (by rw [hp]; exact hi)

theorem reduceRectangular_weight {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N)
    (ε : Fin (2*(k*β)) → Bool) (hp : signProfile p=ε) (i : Fin (2*(k*β))) :
    weight p.val (i.val+1)=reducedSectorWeight ε (reduceRectangular p) i := by
  rw [weight_eq_sectorWeight_of_profile p ε hp,← restoreMagnitude_reduceRectangular p]
  exact sectorWeight_restoreMagnitude (reduceRectangular_valid p) ε i

def liftReducedSector {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool} (y : ReducedSector N k β ε) :
    RectangularPatterns (2*(k*β)) N :=
  ⟨signedLift ε (restoreMagnitude (2*(k*β)) N y.val),
    signedLift_rectangular ε (restoreMagnitude_valid y.property.1)⟩

theorem liftReducedSector_profile {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (y : ReducedSector N k β ε) : signProfile (liftReducedSector y)=ε := by
  apply signProfile_signedLift ε (restoreMagnitude_valid y.property.1)
  intro i hi
  rw [restoreMagnitude_starter]
  exact y.property.2.1 i hi

theorem liftReducedSector_weight {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (y : ReducedSector N k β ε) (i : Fin (2*(k*β))) :
    weight (liftReducedSector y).val (i.val+1)=reducedSectorWeight ε y.val i := by
  rw [weight_eq_sectorWeight_of_profile _ ε (liftReducedSector_profile y)]
  change sectorWeight ε (magnitude (signedLift ε _)) i=_
  rw [magnitude_signedLift]
  exact sectorWeight_restoreMagnitude y.property.1 ε i

theorem liftReducedSector_balanced {N k β : ℕ} {ε : Fin (2*(k*β)) → Bool}
    (y : ReducedSector N k β ε) : Balanced k β (liftReducedSector y).val :=
  (balanced_iff_reducedSectorBalanced _ ε y.val (liftReducedSector_weight y)).mpr y.property.2.2

/-- The source relabelling with every odd-starter sign retained as a label. -/
def signSectorReducedEquiv (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    SignSector N k β ε ≃ ReducedSector N k β ε where
  toFun p := ⟨reduceRectangular p.val.val,reduceRectangular_valid p.val.val,
    reduceRectangular_signs p.val.val ε p.property,
    (balanced_iff_reducedSectorBalanced p.val.val ε _
      (reduceRectangular_weight p.val.val ε p.property)).mp p.val.property⟩
  invFun y := ⟨⟨liftReducedSector y,liftReducedSector_balanced y⟩,liftReducedSector_profile y⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change signedLift ε (restoreMagnitude _ _ (reduceRectangular p.val.val))=p.val.val.val
    rw [restoreMagnitude_reduceRectangular]
    simpa only [p.property] using signedLift_signProfile p.val.val
  right_inv y := by
    apply Subtype.ext
    change (magnitudeReducedEquiv _ _ ⟨magnitude (signedLift ε _),_⟩).val=y.val
    have h := congrArg Subtype.val ((magnitudeReducedEquiv (2*(k*β)) N).apply_symm_apply
      ⟨y.val,y.property.1⟩)
    simpa only [magnitude_signedLift] using h

instance reducedSector_finite (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    Finite (ReducedSector N k β ε) :=
  Finite.of_equiv (SignSector N k β ε) (signSectorReducedEquiv N k β ε)

/-- The union in the source is a sign-labelled sum, so coincident unsigned arrays retain their multiplicity. -/
abbrev ReducedArrays (N k β : ℕ) := Σ ε : Fin (2*(k*β)) → Bool,ReducedSector N k β ε

def gtReducedArraysEquiv (N k β : ℕ) : GT N k β ≃ ReducedArrays N k β :=
  (signSectorEquiv N k β).symm.trans (Equiv.sigmaCongrRight (signSectorReducedEquiv N k β))

theorem signSector_count_eq_reduced (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :
    Nat.card (SignSector N k β ε)=Nat.card (ReducedSector N k β ε) :=
  Nat.card_congr (signSectorReducedEquiv N k β ε)

theorem momentSO_eq_sum_reducedSector_counts (N k β : ℕ) :
    Analytic.momentSO N k β=∑ ε : Fin (2*(k*β)) → Bool,(Nat.card (ReducedSector N k β ε) : ℝ) := by
  rw [Analytic.momentSO_eq_sum_signSector_counts]
  simp only [signSector_count_eq_reduced]

/-- The exact forward relabelling: paper row r+1, column j+1. -/
theorem reduceRectangular_entry {m N : ℕ} (p : RectangularPatterns m N) (r j : ℕ)
    (hc : FreeCell (m-1) r j) :
    reduceRectangular p r j=(p.val r (j+shift (m-1) r)).natAbs := by
  have hr : r<2*(m-1) := by unfold FreeCell at hc; omega
  change restrict (m-1) (dropMagnitudeTop m (magnitude p.val)) r j=_
  rw [restrict,if_pos hc,dropMagnitudeTop,if_pos hr]
  rfl
end BaileyKeating.Orthogonal
