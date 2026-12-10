import BaileyKeating.SymmetryPointRegion
import BaileyKeating.SymplecticVolumeAsymptotic

/-! # The explicit symmetry-point asymptotic and joined-pattern volume

The exact principal specialization identifies the leading coefficient.
The independent lattice count identifies it with the actual region volume.
-/
noncomputable section
namespace BaileyKeating.SymmetryPoint
open Polynomial Finset MeasureTheory Set Filter Asymptotics
open scoped Topology

theorem moment_complex_integral (N s : ℕ) :
    (moment N s : ℂ)=∫ g : Analytic.Sp N,Analytic.charDet g 1^s ∂Analytic.spHaar N := by
  rw [← momentComplex_eq_integral,moment_eq_count,momentComplex_eq_count]
  norm_cast

theorem moment_zero_order (N : ℕ) : moment N 0=1 := by
  rw [moment_eq_product]
  simp [momentPolynomial]

theorem leadingConstant_cast (s : ℕ) :
    (leadingConstant s : ℝ)=(∏ j∈Finset.range s,((2*j+1).doubleFactorial : ℝ))⁻¹ := by
  simp only [leadingConstant,Rat.cast_inv,Rat.cast_prod,Rat.cast_natCast]

def realMomentPolynomial (s : ℕ) : ℝ[X] := (momentPolynomial s).map (algebraMap ℚ ℝ)

theorem realMomentPolynomial_eval (N s : ℕ) :
    (realMomentPolynomial s).eval (N : ℝ)=moment N s := by
  have he := Polynomial.eval₂_at_apply (p := momentPolynomial s) (algebraMap ℚ ℝ) (N : ℚ)
  rw [← Polynomial.eval_map,map_natCast] at he
  exact he.trans (moment_eq_product N s).symm

theorem realMomentPolynomial_degree_leadingCoeff (s : ℕ) :
    (realMomentPolynomial s).natDegree=rootDegree s ∧
      (realMomentPolynomial s).leadingCoeff=(leadingConstant s : ℝ) := by
  have h := momentPolynomial_degree_leadingCoeff s
  constructor
  · rw [realMomentPolynomial,Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,h.1]
  · rw [realMomentPolynomial,Polynomial.leadingCoeff_map,h.2]
    rfl

theorem moment_normalized_tendsto (s : ℕ) :
    Tendsto (fun N : ℕ => moment N s/(N : ℝ)^rootDegree s) atTop (𝓝 (leadingConstant s : ℝ)) := by
  let p := realMomentPolynomial s
  have h := realMomentPolynomial_degree_leadingCoeff s
  have hp : p≠0 := by
    intro he
    have hc := h.2
    rw [show realMomentPolynomial s=0 from he,leadingCoeff_zero] at hc
    have hh : (0 : ℝ)<(leadingConstant s : ℝ) := by exact_mod_cast leadingConstant_pos s
    linarith
  have hd : p.degree=(X^rootDegree s : ℝ[X]).degree := by
    rw [degree_eq_natDegree hp,h.1,degree_X_pow]
  have hc := (p.div_tendsto_leadingCoeff_div_of_degree_eq (X^rootDegree s) hd).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,p,realMomentPolynomial_eval,eval_pow,eval_X,leadingCoeff_pow,leadingCoeff_X,
    one_pow,div_one,h.2] using hc

theorem rootDegree_pos {s : ℕ} (hs : 0<s) : 0<rootDegree s := by
  exact hs.trans_le (Nat.le_add_right s _)

theorem moment_normalized_volume_tendsto {s : ℕ} (hs : 0<s) :
    Tendsto (fun N : ℕ => moment N s/(N : ℝ)^rootDegree s) atTop (𝓝 (regionVolume s)) := by
  obtain ⟨B,_,N₀,h⟩ := moment_volume_error_bound s
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop B)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
  rw [Real.norm_eq_abs]
  exact normalized_power_error (rootDegree_pos hs) (Nat.cast_pos.mpr (by omega)) (h N (by omega))

theorem regionVolume_eq_explicit_of_pos {s : ℕ} (hs : 0<s) :
    regionVolume s=(leadingConstant s : ℝ) :=
  tendsto_nhds_unique (moment_normalized_volume_tendsto hs) (moment_normalized_tendsto s)

theorem regionVolume_zero : regionVolume 0=1 := by
  letI : IsEmpty (ReducedCell 0) := ⟨fun c => by have h := c.property; unfold FreeCell at h; omega⟩
  have hmem : tentUnitVector 0∈region 0 1 := strictCellRegion_pattern zero_le_one (tentUnitVector_strict 0)
  have he : region 0 1=Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    have hv : v=tentUnitVector 0 := Subsingleton.elim _ _
    rw [hv]
    exact hmem
  unfold regionVolume
  rw [he]
  change (Measure.pi (fun _ : ReducedCell 0 => (volume : Measure ℝ)) Set.univ).toReal=1
  rw [Measure.pi_univ]
  simp

theorem regionVolume_eq_explicit (s : ℕ) : regionVolume s=(leadingConstant s : ℝ) := by
  by_cases hs : s=0
  · subst s
    rw [regionVolume_zero]
    simp [leadingConstant]
  · exact regionVolume_eq_explicit_of_pos (Nat.pos_of_ne_zero hs)

theorem volume_region_lt_top (s : ℕ) : volume (region s 1)<⊤ :=
  ((isCompact_Icc : IsCompact (Set.Icc (0 : CellVector s ℝ) (fun _ => 1))).isBounded.subset
    (region_subset_cube s 1)).measure_lt_top

theorem volume_region_dilate (s : ℕ) (a : ℝ) (ha : 0<a) :
    volume (region s a)=ENNReal.ofReal (a^(s*(s+1)/2))*volume (region s 1) := by
  rw [region_dilate_pos s a ha,Measure.addHaar_smul_of_nonneg volume ha.le,
    Module.finrank_pi,card_reducedCell_general,rootDegree_eq]

theorem volume_region_eq_explicit (s : ℕ) :
    volume (region s 1)=ENNReal.ofReal (leadingConstant s : ℝ) := by
  rw [← regionVolume_eq_explicit]
  exact (ENNReal.ofReal_toReal (volume_region_lt_top s).ne).symm

theorem moment_explicit_error_bound (s : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∃ N₀ : ℕ,∀ N : ℕ,N₀≤N →
      |moment N s-(leadingConstant s : ℝ)*(N : ℝ)^(s*(s+1)/2)|≤B*(N : ℝ)^(s*(s+1)/2-1) := by
  simpa only [regionVolume_eq_explicit,rootDegree_eq] using moment_volume_error_bound s

theorem moment_explicit_isBigO (s : ℕ) :
    (fun N : ℕ => moment N s-(leadingConstant s : ℝ)*(N : ℝ)^(s*(s+1)/2)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(s*(s+1)/2-1)) := by
  obtain ⟨B,_,N₀,h⟩ := moment_explicit_error_bound s
  apply IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hp : (0 : ℝ)≤(N : ℝ)^(s*(s+1)/2-1) := by positivity
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using h N hN

theorem symmetry_point_main_theorem (s : ℕ) :
    (∀ N : ℕ,momentComplex N s=(Nat.card (TypeC.Pattern (TypeC.rectangleSignature s N)) : ℂ)) ∧
    (∀ N : ℕ,(realMomentPolynomial s).eval (N : ℝ)=moment N s) ∧
    (realMomentPolynomial s).natDegree=s*(s+1)/2 ∧
    (realMomentPolynomial s).leadingCoeff=(leadingConstant s : ℝ) ∧
    volume (region s 1)=ENNReal.ofReal (leadingConstant s : ℝ) ∧
    (fun N : ℕ => moment N s-(leadingConstant s : ℝ)*(N : ℝ)^(s*(s+1)/2)) =O[atTop]
      (fun N : ℕ => (N : ℝ)^(s*(s+1)/2-1)) := by
  have h := realMomentPolynomial_degree_leadingCoeff s
  exact ⟨fun N => momentComplex_eq_count N s,fun N => realMomentPolynomial_eval N s,
    (h.1.trans (rootDegree_eq s)),h.2,volume_region_eq_explicit s,moment_explicit_isBigO s⟩

end BaileyKeating.SymmetryPoint
