# Selected QICLean source ports

The ports derive from [LionSR/QICLean](https://github.com/LionSR/QICLean),
revision `603fc408b9f4c2a50f2475e1e44843fdc0a9c0ac`, Apache-2.0.
The [licence](LICENSE) and source copyright notices are retained.

`BaileyKeating/TensorPowerCore.lean` adapts the tensor-power constructor
from `QICLean/Representation/SchurWeylCommutant.lean` and the multiplication,
identity and conjugate-transpose proofs from `QICLean/Representation/UnitaryTwirl.lean`.
Its direct finite-product definition, namespace, binders and simplification
steps are adapted to Lean and Mathlib 4.24.0.

`BaileyKeating/UnitaryVectorExtension.lean` adapts `exists_unitary_mulVec_eq`
from `QICLean/Probability/HaarProjection.lean`. It uses `restrict` and the
lowercase `unitary` namespace supported by the pinned version.
These source ports have no transitive companion-project imports.
