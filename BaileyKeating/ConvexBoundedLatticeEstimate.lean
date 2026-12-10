import BaileyKeating.ConvexLatticeEstimate
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Lattice estimates for bounded convex sets, including thin and open sets

No interior assumption is imposed on the final theorem. In the thin case
a nonzero linear functional gives an injective projection deleting one
coordinate. This treats boundary-only sign sectors without adding them to
the full-dimensional coefficient.
-/
noncomputable section
namespace BaileyKeating
open MeasureTheory Set
open scoped Pointwise
variable {ι : Type*} [Fintype ι]

theorem bounded_convex_lattice_count_error {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hb : Bornology.IsBounded K) {p : ι → ℝ} {ε N : ℝ} (hε : 0<ε) (hN : ε⁻¹≤N)
    (hc : Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K)
    [Finite {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K}] :
    |(Nat.card {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ N • K} : ℝ) -
      N^(Fintype.card ι)*(volume K).toReal| ≤
    (volume K).toReal*ε⁻¹*(Fintype.card ι : ℝ)*2^(Fintype.card ι-1)*N^(Fintype.card ι-1) := by
  have hN0 : 0≤N := (inv_nonneg.mpr hε.le).trans hN
  have hfinite : volume (integerTiles (N • K)) ≠ ⊤ := by
    rw [volume_integerTiles]
    exact ENNReal.natCast_ne_top _
  have houter : volume (shiftedDilate K (N+ε⁻¹) (-ε⁻¹ • p)) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (Set.image_mono subset_closure))
    exact (hb.isCompact_closure.image
      ((continuous_const.smul continuous_id).add continuous_const)).measure_lt_top
  have hl := ENNReal.toReal_mono hfinite (measure_mono (integerTiles_inner hK hε hN hc))
  have hu := ENNReal.toReal_mono houter (measure_mono (integerTiles_outer hK hε hN0 hc))
  rw [realVolume_shiftedDilate K _ (sub_nonneg.mpr hN),volume_integerTiles] at hl
  rw [realVolume_shiftedDilate K _ (by positivity),volume_integerTiles] at hu
  exact lattice_sandwich_error _ ENNReal.toReal_nonneg (inv_nonneg.mpr hε.le) hN hl hu

abbrev UnitCubeLatticePoints (K : Set (ι → ℝ)) (N : ℕ) :=
  {z : ι → ℤ // (fun i => (z i : ℝ)) ∈ (N : ℝ) • K}

omit [Fintype ι] in
theorem unitCubeLatticePoint_bounds {K : Set (ι → ℝ)}
    (hc : K ⊆ Set.Icc 0 (fun _ => 1)) (N : ℕ) (z : UnitCubeLatticePoints K N) (i : ι) :
    0≤z.val i ∧ z.val i≤(N : ℤ) := by
  obtain ⟨v,hv,he⟩ := z.property
  have hi := congrFun he i
  change (N : ℝ)*v i=(z.val i : ℝ) at hi
  have h := hc hv
  have hl := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ)≤N) (h.1 i)
  have hu := mul_le_mul_of_nonneg_left (h.2 i) (Nat.cast_nonneg N : (0 : ℝ)≤N)
  constructor
  · exact_mod_cast (by nlinarith : (0 : ℝ)≤(z.val i : ℝ))
  · exact_mod_cast (by nlinarith : (z.val i : ℝ)≤(N : ℝ))

def unitCubeLatticeEncode {K : Set (ι → ℝ)} (hc : K ⊆ Set.Icc 0 (fun _ => 1))
    (N : ℕ) (z : UnitCubeLatticePoints K N) : ι → Fin (N+1) := fun i =>
  ⟨(z.val i).toNat,by
    have h := unitCubeLatticePoint_bounds hc N z i
    have hn : (z.val i).toNat≤N := by omega
    omega⟩

omit [Fintype ι] in
theorem unitCubeLatticeEncode_injective {K : Set (ι → ℝ)}
    (hc : K ⊆ Set.Icc 0 (fun _ => 1)) (N : ℕ) :
    Function.Injective (unitCubeLatticeEncode hc N) := by
  intro z w he
  apply Subtype.ext
  funext i
  have hi := congrArg Fin.val (congrFun he i)
  change (z.val i).toNat=(w.val i).toNat at hi
  have hz := unitCubeLatticePoint_bounds hc N z i
  have hw := unitCubeLatticePoint_bounds hc N w i
  omega

theorem finite_unitCubeLatticePoints {K : Set (ι → ℝ)}
    (hc : K ⊆ Set.Icc 0 (fun _ => 1)) (N : ℕ) : Finite (UnitCubeLatticePoints K N) :=
  Finite.of_injective (unitCubeLatticeEncode hc N) (unitCubeLatticeEncode_injective hc N)

theorem thin_convex_coordinate_annihilator [DecidableEq ι] {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hempty : ¬(interior K).Nonempty) (hne : K.Nonempty) :
    ∃ (f : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι), f (Pi.single i 1)≠0 ∧
      ∀ v∈K,∀ w∈K,f (v-w)=0 := by
  classical
  have hs : affineSpan ℝ K≠⊤ := by
    intro h
    exact hempty (hK.interior_nonempty_iff_affineSpan_eq_top.mpr h)
  have hd : (affineSpan ℝ K).direction≠⊤ := by
    intro h
    exact hs ((AffineSubspace.direction_eq_top_iff_of_nonempty
      (hne.mono (subset_affineSpan ℝ K))).mp h)
  obtain ⟨f,hf,hker⟩ := (affineSpan ℝ K).direction.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hd)
  have hi : ∃ i : ι, f (Pi.single i 1)≠0 := by
    by_contra! h
    apply hf
    apply (Pi.basisFun ℝ ι).ext
    intro i
    simpa only [Pi.basisFun_apply,LinearMap.zero_apply] using h i
  obtain ⟨i,hi⟩ := hi
  refine ⟨f,i,hi,?_⟩
  intro v hv w hw
  exact hker (AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ K hv) (subset_affineSpan ℝ K hw))

theorem thin_unitCubeLatticePoints_card_le [DecidableEq ι] {K : Set (ι → ℝ)}
    (hc : K ⊆ Set.Icc 0 (fun _ => 1))
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (i : ι) (hi : f (Pi.single i 1)≠0)
    (hf : ∀ v∈K,∀ w∈K,f (v-w)=0) (N : ℕ) :
    Nat.card (UnitCubeLatticePoints K N)≤(N+1)^(Fintype.card ι-1) := by
  classical
  let encode : UnitCubeLatticePoints K N → ({j : ι // j≠i} → Fin (N+1)) :=
    fun z j => unitCubeLatticeEncode hc N z j.val
  have hinj : Function.Injective encode := by
    intro z w he
    have hoff (j : ι) (hj : j≠i) : z.val j=w.val j := by
      have h := congrArg Fin.val (congrFun he ⟨j,hj⟩)
      change (z.val j).toNat=(w.val j).toNat at h
      have hz := unitCubeLatticePoint_bounds hc N z j
      have hw := unitCubeLatticePoint_bounds hc N w j
      omega
    obtain ⟨v,hv,hv'⟩ := z.property
    obtain ⟨u,hu,hu'⟩ := w.property
    have hzero : f ((fun j => (z.val j : ℝ))-(fun j => (w.val j : ℝ)))=0 := by
      rw [← hv',← hu',← smul_sub,map_smul,hf v hv u hu,smul_zero]
    have hsingle : (fun j => (z.val j : ℝ))-(fun j => (w.val j : ℝ))=
        ((z.val i : ℝ)-(w.val i : ℝ)) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext j
      by_cases hj : j=i
      · subst j
        simp
      · simp [hj,hoff j hj]
    rw [hsingle,map_smul,smul_eq_mul] at hzero
    have heq : z.val i=w.val i := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hi)
    apply Subtype.ext
    funext j
    by_cases hj : j=i
    · simpa only [hj] using heq
    · exact hoff j hj
  have h := Nat.card_le_card_of_injective encode hinj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq] using h

theorem interior_nonempty_coordinate_cube {K : Set (ι → ℝ)}
    (hi : (interior K).Nonempty) :
    ∃ (p : ι → ℝ) (ε : ℝ), 0<ε ∧
      Set.Icc (fun i => p i-ε) (fun i => p i+ε) ⊆ K := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨p,δ/2,half_pos hδ,?_⟩
  intro u hu
  apply hsub
  rw [Metric.mem_ball,dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq,abs_lt]
  have hl := hu.1 i
  have hh := hu.2 i
  constructor <;> linarith

/-- Uniformly in natural dilations, including convex sets with empty interior.
The constant depends on the set; no rationality or closedness is required. -/
theorem convex_unitCube_lattice_count_error {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hc : K ⊆ Set.Icc 0 (fun _ => 1)) :
    ∃ B : ℝ, 0≤B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      |(Nat.card (UnitCubeLatticePoints K N) : ℝ)-
        (N : ℝ)^(Fintype.card ι)*(volume K).toReal| ≤
        B*(N : ℝ)^(Fintype.card ι-1) := by
  classical
  by_cases hi : (interior K).Nonempty
  · obtain ⟨p,ε,hε,hcube⟩ := interior_nonempty_coordinate_cube hi
    refine ⟨(volume K).toReal*ε⁻¹*(Fintype.card ι : ℝ)*2^(Fintype.card ι-1),
      by positivity,⌈ε⁻¹⌉₊,?_⟩
    intro N hN
    letI := finite_unitCubeLatticePoints hc N
    exact bounded_convex_lattice_count_error hK
      ((isCompact_Icc : IsCompact (Set.Icc (0 : ι → ℝ) (fun _ => 1))).isBounded.subset hc)
      hε ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)) hcube
  · have hzero : volume K=0 := by
      apply measure_mono_null (μ := volume) ?_ (hK.addHaar_frontier volume)
      rw [frontier,Set.not_nonempty_iff_eq_empty.mp hi,diff_empty]
      exact subset_closure
    by_cases hne : K.Nonempty
    · obtain ⟨f,i,hfi,hf⟩ := thin_convex_coordinate_annihilator hK hi hne
      refine ⟨2^(Fintype.card ι-1),by positivity,1,?_⟩
      intro N hN
      rw [hzero,ENNReal.toReal_zero,mul_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
      have hcount : (Nat.card (UnitCubeLatticePoints K N) : ℝ)≤
          ((N : ℝ)+1)^(Fintype.card ι-1) := by
        exact_mod_cast thin_unitCubeLatticePoints_card_le hc f i hfi hf N
      calc
        _ ≤ ((N : ℝ)+1)^(Fintype.card ι-1) := hcount
        _ ≤ (2*(N : ℝ))^(Fintype.card ι-1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N+1≤2*N)) _
        _ = _ := mul_pow _ _ _
    · have he : K=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      refine ⟨0,le_rfl,1,?_⟩
      intro N _
      haveI : IsEmpty (UnitCubeLatticePoints K N) := ⟨fun z => by
        obtain ⟨v,hv,_⟩ := z.property
        simp only [he,mem_empty_iff_false] at hv⟩
      simp only [Nat.card_of_isEmpty,Nat.cast_zero,hzero,ENNReal.toReal_zero,
        mul_zero,sub_self,abs_zero,zero_mul,le_refl]

end BaileyKeating
