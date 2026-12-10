# Mathematical differences

Locations refer to arXiv:1910.12576v2.

## C1 — Printed orthogonal chart error

§5.2 lines 2146–2180. For `N=1,k=1,β=2,ε=(+,+,+,−)`, reduced rows `(0);(1);(1,0);(1);(a)` with `a=0,1` restore to valid signed rows `(0);(1);(1,0);(1,1);(1,1,a);(1,1,1);(1,1,1,−1)`. Weights are `0,−1,a−1,−a`; either gives balance. Printed free coordinates drop the final entry, so the two arrays project to the same point. [Lean counterexample](BaileyKeating/OrthogonalPrintedPivotCounterexample.lean#L77). The corrected chart removes the first entry of row 2 and the first entries of rows (4nβ-1), (1≤n<k), in paper indices. The internally rescaled boundary columns are adjacent unit differences. Normalisation divides only a separately proved even form. Inverse reconstruction is integral and commutes with change from integers to reals. The continuous reflection uses (4kβ-2-n) from Definition 5.1; the printed continuous bullet instead uses (4kβ-n). Retaining the signed moment and count while substituting these corrected volumes is the precise repair. No equality with the printed chart volume follows. [Elimination](BaileyKeating/OrthogonalCoordinateElimination.lean) · [Coefficient](BaileyKeating/OrthogonalRegionVolume.lean#L64).

Theorem 1.2 uses corrected integral chart volumes. Equality with the printed coefficient is not established.

## C2 — Symplectic index interpretation

§4.2 lines 781–797. The boundary-row exclusions in the displayed `S^Sp` must apply to *both* row ranges before the union restoring shorter boundary rows. For (k=2,β=1), retaining the lower-range pivot ((m,n)=(2,4)) gives nine retained cells instead of eight. Apply the explicit `extra_coord_sympl1–3` formulas to define (T) and take its complement; this also avoids the unreliable prose list. Lean uses the paper column (min(2nβ,2(k-n)β)) at row (4nβ) plus ((1,4kβ-1)). [Pivots](BaileyKeating/SymplecticPivotCells.lean) · [Cardinality](BaileyKeating/SourceCoordinateSplit.lean#L32).

Theorem 1.1 uses the explicit determined-coordinate prescription.

## C3 — Parameter boundaries and exceptional case

Theorems 1.1–1.2 (TeX 150–166), Proposition 5.1 and Proposition 5.2 (1753–1787). Theorems 1.1–1.2 use ℕ for (k,β), with introductory prose allowing nonnegative parameters. The two leading-volume formulas need (k,β>0). E.g. (β=0,k>0) has moment one, while the printed exponent is (-k). For SO, (N>0) is essential to the positive-rank polynomial, since (N=0) has value one at ((1,1)), while the unique positive-rank polynomial gives two there. In Proposition 5.1 “equivalent (but disjoint)” cannot mean equal cardinalities of the constrained top sectors: Proposition 5.2 gives (2N+1) and (1). In the displayed special-case proof the signed first weight is `sgn(a) * abs(a) = a`, not `sgn(a) * a`; either displayed balance has the same zero condition, but the weight itself must use the absolute values prescribed in Definition 2.6. [Actual weights](BaileyKeating/RankTwoOrthogonalPatterns.lean) · [Rank-zero obstruction](BaileyKeating/OrthogonalPolynomialTail.lean#L57).

The leading-volume statements require positive parameters. Orthogonal polynomiality requires positive rank.

## C4 — Alternative polynomiality proof

In §3 lines 469–475, interpreting every fixed angular Laurent coefficient after confluence as polynomial for all positive ranks is false. The ((1,1)) frequency (-8) count is zero for (N<4) and ((N-3)(N-2)/2) for (N≥4); any polynomial agreeing on the tail takes value one at (N=1). This says nothing adverse about the zero-frequency claim. In both cases the project proves a polynomial tail and derives global agreement by quasipolynomial collapse, with periods and witnesses constructed. [Obstruction](BaileyKeating/FourierPolynomialityObstruction.lean#L111) · [Sp proof](BaileyKeating/GeneralSymplecticPolynomiality.lean) · [SO proof](BaileyKeating/GeneralOrthogonalPolynomiality.lean).

Proposition 3.1 is proved by polynomial tails and constructed Ehrhart quasipolynomials.

## C5 — Printed Schur normalisation error

Definition 2.7 and the following ratio (TeX 268–278). At zero last part, `ν=ν⁻` and the orthogonal Schur definition takes a set union. For the all-zero signature the GT sum is 1 and the identical numerator and denominator determinants give printed value 2 on the regular locus. The prefactor must be (1) for zero last part and (2) otherwise. The positive-rank rectangular uses keep the factor 2. [Lean exact ratio](BaileyKeating/OrthogonalWeylGT.lean#L79).

Positive-rank rectangular applications retain factor two.

## C6 — Scope of quotient formulas

Definitions 2.5 and 2.7 (TeX 232–278), Propositions 2.1–2.2 (370–380) and 2.4 (421–426). The formulas use Laurent expressions and quotients. For zeros of variables one needs polynomial extension of the *whole* expression. For zeros of a quotient denominator one must cancel or extend the whole sum. In Lean, termwise totalised division is not that extension. For example, at `M=N=1,x=1`, the expected value of `det(I−g)` for Haar `Sp(2)` is 2 and both displayed CFKRS denominators equal zero. The quotient theorem requires regularity and the cleared/GT identity supplies the actual application. [Regular type](BaileyKeating/CFKRSSignSum.lean#L104) · [Cleared identity](BaileyKeating/CFKRSClearedIdentity.lean#L65).

The angular applications have the required identities on nonzero unit phases.

## C7 — Scope of the lattice estimate

Theorem 2.3, lines 403–410. The usual large-radius Big-O reading has no small-radius defect. If read as one uniform bound for every positive radius, it needs a cutoff such as `ρ≥1`, or an error proportional to `max(1,ρ)^(L−1)`. In dimension 2 the disc of radius `ρ<1` about the origin has count 1 and area `πρ²`. The discrepancy tends to 1 as `ρ→0`. The Lean fixed-region natural-dilation result does not assert the uniform large-radius theorem either. The large-rank application is covered. [Lean bound](BaileyKeating/ConvexBoundedLatticeEstimate.lean#L162).

The fixed-set natural-dilation estimates suffice for the main asymptotics.
