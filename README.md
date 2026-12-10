# Symplectic and orthogonal moments of moments in Lean

This library formalises principal results of Assiotis, Bailey and Keating,
*On the moments of the moments of the characteristic polynomials of Haar distributed symplectic and orthogonal matrices*,
[arXiv:1910.12576v2](https://arxiv.org/abs/1910.12576v2), 30 November 2022.

For fixed natural parameters, the symplectic moment is one rational polynomial at every natural rank.
The orthogonal moment is one rational polynomial at every positive rank.
For positive parameters, the library proves exact degrees, strictly positive leading volumes,
and the one-degree-lower Big-O error. The degrees are
$k\beta(2k\beta+1)-k$ for the symplectic case and
$k\beta(2k\beta-1)-k$ for the nonexceptional orthogonal case. The orthogonal coefficient uses corrected integral charts.
The exceptional orthogonal pair has value $2(N+1)$ for $N>0$ and value one at $N=0$.
The symplectic symmetry-point expectation has an exact product formula and a leading
constant equal to the reciprocal product of odd double factorials.

The main exports are `BaileyKeating.symplectic_main_theorem`,
`BaileyKeating.orthogonal_corrected_main_theorem`, and
`BaileyKeating.SymmetryPoint.symmetry_point_main_theorem`.

With Lean 4.24.0 and the pinned Mathlib revision available, build and check using

```sh
lake build
python3 verification/check.py
bash scripts/verify.sh
```

The source checker requires Python 3.11 or later. Sandboxed Comparator checking
on Linux x86-64 is available through `bash scripts/verify-comparator.sh`.
This obtains pinned public checking tools and requires Landlock.

[Correspondence](CORRESPONDENCE.md) records hypotheses and omissions.
[Corrections](CORRECTIONS.md) explains differences from the printed paper.
[Verification instructions](VERIFICATION.md) and the [verification report](VERIFICATION_REPORT.md)
describe the evidence. Dependency pins and attributions appear in
[DEPENDENCIES.md](DEPENDENCIES.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

Licensed under [Apache License 2.0](LICENSE).
