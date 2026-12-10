# Correspondence with the paper

The source is [arXiv:1910.12576v2](https://arxiv.org/abs/1910.12576v2),
30 November 2022. Line ranges refer to that version's TeX source.
Short declaration names below are relative to `BaileyKeating`.

The groups are the compact matrix groups $Sp(2N)$ and $SO(2N)$.
Outer Haar measures have total mass one. Angular Haar measure has period $2\pi$
and total mass one, matching the printed factor $1/(2\pi)$.
GT arrays use zero-based indices and zero padding outside valid cells.
Real coordinates carry product Lebesgue measure. Big-O is along natural ranks
with constants depending on fixed parameters.
The principal exports have no external mathematical proposition as a hypothesis.
Positivity, count identities and volume identifications are conclusions.

**Faithful** denotes the printed claim on its domain. **Equivalent with justification**
denotes a proved representation change. **Requiring correction** refers to
[CORRECTIONS.md](CORRECTIONS.md). **Partial** denotes a narrower interface and
**Missing** denotes an absent endpoint.

## Principal results

| Paper location and target | Lean declaration | Verdict and actual scope |
|---|---|---|
| §1.1, Eq. (2), normalized Haar moments of moments (TeX 122–138) | `Analytic.momentSp_eq_interval`, `Analytic.momentSO_eq_interval` | **Equivalent with justification.** The exact literal interval formulas have `(2*π)⁻¹`, the complex determinant with `exp(-I*t)`, norm to `2*β`, outer power `k` and the actual probability-Haar measure. The group and measure definitions are in [CompactSymplectic](BaileyKeating/CompactSymplectic.lean), [CompactSpecialOrthogonal](BaileyKeating/CompactSpecialOrthogonal.lean), [SymplecticMoments](BaileyKeating/SymplecticMoments.lean) and [OrthogonalMoments](BaileyKeating/OrthogonalMoments.lean). |
| Theorem 1.1, polynomiality (150–157) | `Polynomiality.momentSp_polynomial`, `Polynomiality.printedCount_polynomial` | **Faithful.** For each natural pair `k,β`, one rational polynomial works for every natural `N`. Includes zero rank/order/exponent under the project's empty conventions. |
| Theorem 1.1, asymptotic and volume (150–157, §4.2) | `symplectic_main_theorem`, `sourceRegionVolume_pos` | **Equivalent with justification** with the intended coordinate prescription `extra_coord_sympl1–3` and positive `k,β`. The exact degree is `kβ(2kβ+1)-k`. The theorem gives the one-degree-lower Big-O and positivity, in addition to the polynomial and count. The literal free-index transcription needs clarification (C2). |
| Theorem 1.2, polynomiality (159–166) | `Polynomiality.momentSO_polynomial_pos`, `Polynomiality.orthogonal_gtCount_polynomial_pos` | **Faithful** for positive rank. One rational polynomial for each natural pair at every `N>0`. Continuation to `N=0` fails already at `(1,1)` (C3). |
| Theorem 1.2, exceptional `(1,1)`, Proposition 5.2 (1772–1787) | `Analytic.momentSO_one_one`, `Analytic.momentSO_one_one_all_ranks`, `Orthogonal.card_gt_one_one` | **Faithful** at `N>0`. Positive-top count `2N+1` and negative-top count `1`, giving `2(N+1)`. At zero the coincident top sectors give the single empty-rank value one. See C3 about the displayed derivation and adjacent prose. |
| Theorem 1.2, remaining cases, §5.2 coefficient (159–166, 2146–2226) | `orthogonal_corrected_main_theorem`, `Orthogonal.momentSO_volume_isBigO`, `Orthogonal.leadingVolume_pos` | **Requiring correction** for the literal printed volume definition. The corrected theorem is unconditional for positive `k,β` and `2≤kβ`, with degree `kβ(2kβ−1)−k`, strict positivity, exact signed count and same strength of remainder. Its coefficient uses corrected integral charts. See C1. |
| §1.2, unitary comparison remark (169) | — | **Missing.** No theorem about the actual `U(N)` moment or its exponent. The cited unitary comparison is outside the two group results. |
| Proposition 3.1 (452–455) | `Polynomiality.momentSp_polynomial`, `Polynomiality.momentSO_polynomial_pos` | **Faithful** on their source rank domains. They assert existence of a *single* polynomial with uniform rank coverage, not a polynomial separately chosen at each rank. Rational coefficients strengthen the real-valued assertion. |
| §3 proof, Fubini/inverse phase pairs and zero frequency (460–477), §4.1 Eq. `mom_sympl_fubini` | `Analytic.momentSp_fubini`, `Analytic.momentSO_fubini`, `Analytic.jointHaarGenerating_eq_patternGenerating`, `Analytic.jointHaarGeneratingSO_eq_patternGenerating` | **Equivalent with justification.** Independent probability angular factors and `β` copies of each phase and inverse give the source blocks. Orthogonality of circle monomials imposes the identical integer block balances. |
| §3 proof, cancellation and polynomiality of Laurent coefficients | `Analytic.momentSp_eq_lhopital_integral`, `Polynomiality.momentSp_eventually_polynomial`, `Polynomiality.momentSO_eventually_polynomial`, `not_polynomial_twisted_jointHaarGenerating_positive` | **Requiring correction** if the printed coefficientwise argument is read at all ranks. The project proves an actual twisted nonzero coefficient is not polynomial even for positive ranks. Its completed constant-term proof uses finite even rays, a polynomial tail and constructed Ehrhart constituents. This repairs the proof route while retaining the proposition. See C4. |

## Preliminaries and auxiliary formulas

| Paper location and target | Lean declaration | Verdict and actual scope |
|---|---|---|
| §1.1, conjugate unit-circle eigenvalues and Eq. (1) | `Analytic.exists_sp_eq_conjugate_torus`, `Analytic.exists_so_paired_roots`, `Analytic.soRoots_map_inv`, `Analytic.characteristic_conj`, `Analytic.characteristicSO_conj` | **Equivalent with justification.** Actual symplectic torus conjugacy and orthogonal spectral pairing support the determinant conjugation and phase reversal. The SO root-pairing argument works through the doubled unitary model and determinant-one product, with self-inverse roots handled. |
| Definition 2.1, signed and nonnegative signatures (195–197) | `TypeC.RectanglePartition`, `TypeC.rectangleSignature`, `Orthogonal.TopPattern`, `Orthogonal.RectPattern` | **Partial** as a standalone definitions library. The implemented nonnegative signature is arbitrary up to a freely chosen bound, with reflection of the last entry encoded by magnitudes and a signed top. There is no separate unrestricted signed-signature interface needed for the main results. |
| Definitions 2.2–2.3, interlacing and half patterns (199–220) | `HalfPattern`, `TypeC.InterlacesSame`, `TypeC.InterlacesNext`, `Orthogonal.SourcePattern` | **Equivalent with justification** for all used carriers. Padded valid cells have `2*j≤r`. Same-size and next-size interlacing and row ordering are derived, with the fixed row-length convention. For general standalone half patterns over arbitrary signed rows, coverage is **partial**. |
| Definition 2.4, symplectic GT object and weights (223–230) | `TypeC.Pattern`, `TypeC.patternMonomial`, `TypeC.rectangularPatternEquiv` | **Equivalent with justification.** Natural entries, (2M) rows, exact top row, and integer exponents from even/odd/previous-even sums with the missing row zero. All nonnegative top signatures fit some bound. |
| Definition 2.5 and its Weyl ratio (232–243) | `TypeC.gtSymplecticSchur`, `TypeC.gtSymplecticSchur_printed_determinants`, `TypeC.gtSymplecticSchur_eq_weyl_ratio` | **Equivalent with justification** on nonzero variables. The GT sum is finite by proved boundedness. The cleared determinant identity holds at collisions. The quotient requires a nonzero denominator or its unique continuous extension on units. |
| Definition 2.6, signed orthogonal GT object and weights (251–265) | `Orthogonal.pattern_iff_sourcePattern`, `Orthogonal.weight`, `Orthogonal.patternMonomial` | **Partial** for the full definition, **equivalent with justification** for the integer application. The adapter derives both signed interlacing and every applicable absolute starter bound. The sign of zero and missing initial starter are +1. All-half-integer signatures/patterns are omitted, as anticipated by the source footnote for the rectangular integer application. |
| Definition 2.7, union of orthogonal GT weights (268–273) | `Orthogonal.TopPatterns`, `Orthogonal.gtOrthogonalSchur`, `Orthogonal.rectangularTopEquiv` | **Equivalent with justification** for integral top magnitudes and nonzero variables. The two possible signed last entries are one entry when its magnitude is zero, exactly the union convention. |
| Formula after Definition 2.7, orthogonal cosine ratio (274–278) | `Orthogonal.gtOrthogonalSchur_printed_determinants`, `Orthogonal.gtOrthogonalSchur_eq_printed_ratio` | **Requiring correction.** Lean has factor 1 when the last part is zero and 2 otherwise. The all-zero signature already refutes the unconditional printed factor 2. See C5. |
| Propositions 2.1–2.2, Bump–Gamburd (370–380) | `Analytic.averageCharacteristicProduct_eq_rectangle`, `Analytic.averageCharacteristicProductSO_eq_rectangle` | **Partial** as literally quantified over all complex tuples. All nonzero complex variables are covered, including repeated, reciprocal and singular unit tuples. Zero inputs on the right require a polynomial-extension interface. The later angular applications have explicit units, so this restriction leaves no premise in the main theorems. |
| Theorem 2.3, dimension-only bound for arbitrary bounded convex sets (403–410) | `convex_unitCube_lattice_count_error`, `bounded_convex_lattice_count_error` | **Partial.** The used result proves an eventual bound for natural dilates of each fixed convex subset of the unit cube. Its constant and threshold may depend on the *set*. The general uniform ball-radius estimate with constant depending only on dimension is absent. Covers empty and thin sectors, including nonclosed ones, which is sufficient for these applications. See C7 on the radius convention. |
| Proposition 2.4, Sp CFKRS (421–426) | `Analytic.averageCharacteristicProduct_cfkrs`, `Analytic.averageCharacteristicProduct_cleared` | **Equivalent with justification** on the regular locus of nonzero variables, where the termwise quotient is defined. The cleared identity and finite confluence cover the repeated-phase application. **Partial** for the all-complex extension as printed (C6). |
| Proposition 2.5, SO CFKRS (428–433) | `Orthogonal.clearedRectangleIdentity`, `Polynomiality.orthogonal_formal_repeated_rectangle_evenRaySpan` | **Missing** as the standalone printed sign-sum formula. The project uses a cleared cosine-alternant and repeated-node jets to obtain the needed orthogonal even rays. This supplies the main proof prerequisite by another route. |
| §2.1 prose, identification with characters of all irreducibles (193, 241, 273) | `TypeC.gtSymplecticSchur_printed_determinants`, `Orthogonal.gtOrthogonalSchur_eq_printed_ratio` and local standard/quadratic character identifications | **Partial.** Determinant identities and the actual Haar identities are proved directly. The project has no general irreducible representation construction and character-identification theorem for every signature. For a nonzero last part the orthogonal union sum combines the two signed characters on SO, rather than representing a single irreducible SO character. In rank one this is the sum of the weights `x^n` and `x^(-n)`. |

## Combinatorial, volume and symmetry-point results

| Paper location and target | Lean declaration | Verdict and actual scope |
|---|---|---|
| Proposition 4.1 (485–491), rectangular symplectic count | `Analytic.momentSp_complex_eq_gt_count`, with real equality by cast injectivity | **Equivalent with justification.** The count has top `N^(2kβ)`, (4kβ) rows, and the exact (k) adjacent block equalities. The integer grid padding has a single value outside valid cells. |
| Definition 4.1, Eq. (19), Proposition 4.2 (516–565) | `gtSpPrintedEquiv`, `gtSpArrayEquiv_entry`, `gtSpArrayEquiv_symm_entry`, `balanced_even_iff`, `balanced_odd_iff`, `Analytic.momentSp_eq_printed_count` | **Equivalent with justification.** Removes exactly the forced `N` entries. Lower and reversed upper blocks, including the odd central equation, agree with the printed grouping. Both directions of the relabelling are proved. |
| §4.2, continuous chamber, constraints, (S,T), convexity and dimension (773–807) | `sourceRealRegion_eq_image`, `sourceBalancedEquiv`, `card_sourceFreeCell`, `convex_sourceRealRegion`, `sourceRealRegion_subset_cube` | **Equivalent with justification** to the intended pivot formulas. Bounds and reflected half-pattern interlacing imposed after linear reconstruction. Exactly (k) pivots, existence/uniqueness and finite cube dimension established. The types use the intended pivot equations rather than every literal reading of the set-builder (C2). |
| §4.2, lattice identity, dilation and leading asymptotic (809–827) | `printedSourceIntegerRegionEquiv`, `momentSp_eq_sourceIntegerDilatedRegionPoints`, `volume_sourceRealRegion_dilate`, `momentSp_volume_isBigO`, `momentSp_normalized_tendsto`, `momentSp_isEquivalent_volume` | **Equivalent with justification** in those coordinates. Real and integral linear reconstruction commute with casts and preserve the standard lattice. Volume has product Lebesgue normalization, and the normalized limit and asymptotic equivalence supplement the printed stronger quantitative remainder. |
| Lemma 4.3, positive volume (831–end of §4.2) | `sourceInteriorPoint_mem_interior`, `sourceRegionVolume_pos` | **Equivalent with justification.** Explicit strict point and neighborhood in the exact reconstructed unit region. Positive finite volume is proved for every positive pair. |
| §4.3 main symmetry-point asymptotic and Proposition 4.4, Haar integral and count (1606–1623) | `SymmetryPoint.moment_complex_integral`, `SymmetryPoint.momentComplex_eq_count`, `SymmetryPoint.moment_explicit_isBigO` | **Equivalent with justification.** The actual complex Haar integral equals the cast of the real moment and the literal (2s)-row count. No modulus or angular integration inserted. Positive (s) has the printed (O_s(N^{d-1})) remainder. (s=0) is separately exact. |
| Proposition 4.5, joined half-pattern region and asymptotic (1625–1633) | `SymmetryPoint.rectangularIntegerEquiv`, `SymmetryPoint.card_reducedCell_general`, `SymmetryPoint.moment_volume_error_bound` | **Equivalent with justification.** Two continuous half patterns sharing one top row, no balances. A proved equivalence to its integer points and dimension `s(s+1)/2` give the natural-rank quantitative estimate. |
| Lemma 4.6, continuous half-pattern fiber determinant (1635–1646) | — | **Missing.** The arbitrary fixed real top-row fiber volume identity is not a consequence exported by the joined-pattern result. |
| Proposition 4.7, exact unit-region volume (1648–1654) | `SymmetryPoint.volume_region_eq_explicit`, `SymmetryPoint.leadingConstant_cast` | **Faithful.** Actual finite product Lebesgue volume is the reciprocal product of odd double factorials. Includes unit volume in zero dimensions for (s=0). |
| §4.3 proof of Proposition 4.7, squared fiber integral / Andréief / Cauchy (1656–1671) | `SymmetryPoint.moment_eq_product`, `SymmetryPoint.realMomentPolynomial_degree_leadingCoeff`, `SymmetryPoint.regionVolume_eq_explicit` | **Missing** as the stated intermediate integral and determinant identities in this application. The checked exact product gives the leading coefficient, then uniqueness of the normalized limit identifies the same volume. |
| §4.3 closing remark, analogous SO symmetry-point result (1673–1675) | — | **Missing.** The remark cites the existing literature and gives no formula. There is no checked analogous arbitrary-(s) positive-rank SO symmetry-point asymptotic or region-volume formula here. |
| Proposition 5.1 (1753–1766), constrained signed GT count | `Analytic.momentSO_eq_gt_count`, `Orthogonal.pattern_iff_sourcePattern` | **Equivalent with justification.** (4kβ−1) rows, both signed top rows with coincident values deduplicated, absolute row sums with consecutive starter signs, exact equalities of the adjacent signed weight blocks. The prose suggestion of equivalence of the two constrained top sectors should be qualified (C3). |
| Definition 5.1, Eq. `orthobij`, Proposition 5.3 (1829–1887) | `Orthogonal.signSectorReducedEquiv`, `Orthogonal.gtReducedArraysEquiv`, `Orthogonal.reduceRectangular_entry`, `Orthogonal.momentSO_eq_sum_reducedSector_counts` | **Equivalent with justification** for the integer definition. The forced final row and forced triangle are removed. A sigma type retains labels and multiplicity. Negative starters have strictly positive magnitude; at `N=0` the deleted top starter also forces positive sign. The equivalence of the uniform balance equations with the reduced-sector equations is `Orthogonal.balanced_iff_reducedSectorBalanced` in [OrthogonalReducedArrays](BaileyKeating/OrthogonalReducedArrays.lean). |
| §5.2 continuous row reflection and printed free chart (2140–2180) | `Orthogonal.printedCounterexampleProjection_not_injective`, `Orthogonal.balanceCoordinateEquiv`, `Orthogonal.freeRealRegionEquiv` | **Requiring correction.** The displayed continuous row reflection is off by two and the printed fixed coordinate projection can lose information. The checked corrected chart uses the same continuous inequalities and signed balance equations with the preserved discrete reflection. See C1. |
| §5.2, sector lattice counts, dilation, sum of volumes, asymptotic and Lemma 5.4 (2181–2226) | `Orthogonal.signSectorFreeRegionEquiv`, `Orthogonal.momentSO_eq_sum_integerDilatedFreeRegionPoints`, `Orthogonal.volume_freeRealRegion_dilate`, `Orthogonal.positive_sectorVolume_pos`, `Orthogonal.leadingVolume_pos`, `Orthogonal.momentSO_volume_isBigO` | **Requiring correction** for the literal printed charts, **equivalent with justification** for the repaired definition. Positive dilations preserve strict facets; thin/empty sectors contribute zero volume and still have the stated error. The all-positive sector has proved full-dimensional interior and positive volume. |

## Examples, remarks and appendices

| Paper location | Lean declaration | Verdict and actual scope |
|---|---|---|
| §6.1, Sp ((1,1)) (2234) | `momentSp_one_one` | **Faithful** for the explicit triangular polynomial, including zero rank. |
| §6.1, Sp ((1,2)) (2235–2236) | — | **Missing** as the explicit polynomial identity. |
| §6.1, Sp ((1,3)) (2237–2247) | — | **Missing** as the explicit polynomial identity. |
| §6.1, Sp ((2,1)) (2248) | — | **Missing** as the explicit polynomial identity. Small exact tests are illustrative. |
| §6.1, Sp ((3,1)) (2249–2253) | — | **Missing** as the explicit polynomial identity. |
| §6.2, SO ((1,1)) (2259) | `Analytic.momentSO_one_one` | **Faithful** at `N>0`, as in Proposition 5.2. |
| §6.2, SO ((1,2)) (2260) | — | **Missing** as the explicit polynomial identity. |
| §6.2, SO ((1,3)) (2261–2265) | — | **Missing** as the explicit polynomial identity. |
| §6.2, SO ((2,1)) (2267) | — | **Missing** as the explicit polynomial identity. |
| §6.2, SO ((3,1)) (2268–2269) | — | **Missing** as the explicit polynomial identity. |
| §6 introduction, Toeplitz/Hankel method for computing examples (2229–2230) | — | **Missing.** The implementation does not export those determinant formulas. |
| End of paper (2272 onward) | — | There is no appendix in v2. The acknowledgements and bibliography contain no extra targets. Commented-out alternatives for other components of (O(2N)) are outside the printed paper. |

General polynomiality and degree results apply to the parameter pairs in §6. They do not specify the eight missing explicit coefficient lists. Context about zeta functions, other compact groups, and prospective extensions is contextual material rather than a statement claimed by this Lean project.


## Comparison interfaces

The twelve interfaces are in [Solution](comparators/Solution.lean) and
[CorrectedOrthogonal.Solution](comparators/CorrectedOrthogonal/Solution.lean).
Exact signatures appear in [statements.json](verification/statements.json).

The main challenge has 53 transitive project imports and excludes its eleven
production endpoint modules. The corrected orthogonal challenge has 204 imports
through its signed reconstruction maps. It contains count proofs, while
`OrthogonalRegionVolume`, `OrthogonalVolumeAsymptotic`,
`GeneralOrthogonalPolynomiality` and `OrthogonalMainTheorem` are excluded.
