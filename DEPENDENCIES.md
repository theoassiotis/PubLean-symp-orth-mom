# Dependencies

The toolchain is `leanprover/lean4:v4.24.0`, release commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
The existing TOML Lake configuration and lockfile are included.
Every external package is public and pinned by its full revision.

| Package | Revision |
| --- | --- |
| [mathlib](https://github.com/leanprover-community/mathlib4.git) | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| [plausible](https://github.com/leanprover-community/plausible) | `dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805` |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient) | `99657ad92e23804e279f77ea6dbdeebaa1317b98` |
| [importGraph](https://github.com/leanprover-community/import-graph) | `d768126816be17600904726ca7976b185786e6b9` |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4) | `556caed0eadb7901e068131d1be208dd907d07a2` |
| [aesop](https://github.com/leanprover-community/aesop) | `725ac8cd67acd70a7beaf47c3725e23484c1ef50` |
| [Qq](https://github.com/leanprover-community/quote4) | `dea6a3361fa36d5a13f87333dc506ada582e025c` |
| [batteries](https://github.com/leanprover-community/batteries) | `8da40b72fece29b7d3fe3d768bac4c8910ce9bee` |
| [Cli](https://github.com/leanprover/lean4-cli) | `91c18fa62838ad0ab7384c03c9684d99d306e1da` |

The selected QICLean tensor and unit-vector proofs are included directly in
`BaileyKeating/TensorPowerCore.lean` and `BaileyKeating/UnitaryVectorExtension.lean`.
Their licence and provenance are retained in [vendor/QICLean](vendor/QICLean/README.md).
These complete ports have no transitive companion-project imports.
No external QICLean package is required.

The optional checking tools are fixed public revisions listed in [VERIFICATION.md](VERIFICATION.md).
