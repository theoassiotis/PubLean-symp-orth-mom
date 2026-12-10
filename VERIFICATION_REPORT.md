# Verification report

The mathematical snapshot identifier is SHA-256
`0c22807018dba7ab8d64439e908dee2c35cc1cbf147cf0d0ecf0580778912dfc`.
[Source manifest](verification/source.json) and [file hashes](verification/files.sha256)
identify the packaged inputs.

## Historical verification, 5 December 2026

| Check | Recorded outcome |
| --- | --- |
| Ordinary Lean project build | Exit 0, 3,681 jobs. |
| Four challenge and solution modules | Exit 0. Twelve intentional challenge placeholders only. |
| Sandboxed Comparator, main bundle | Exit 0. Eleven statement comparisons, permitted-axiom check and fresh Lean kernel replay accepted. |
| Sandboxed Comparator, corrected orthogonal bundle | Exit 0. Statement comparison, permitted-axiom check and fresh Lean kernel replay accepted. |
| Separate Lean kernel replay | Both solution modules exited 0. |
| Transitive axiom probes | All twelve interfaces used only propext, Classical.choice and Quot.sound. |
| Nanoda independent kernel | Exporter and checker exited 0 for both bundles. 57,815 and 56,791 declarations checked with no errors. |
| Production declaration audit | Exit 0 for all production modules and both solution modules. |

The historical inputs have identical executable Lean tokens to this snapshot.
The two Comparator configurations and the transport patch are byte-identical.
Dependency revisions, toolchain and Lake configuration are retained.
Packaging changes to verification launchers replace source-history checks with
portable snapshot checks. Their execution is outside the historical evidence.

The Linux sandbox used Landlock ABI v8 and reported that newer pathname UNIX
socket and UDP default restrictions require ABI v9 and v10.
A different host's strict probe failed with ABI v0. The initial export launcher
failed because Landrun consumed an argument separator. The included patch fixed it.
The run that passed both Comparator bundles and the ordinary build exited 1
after a supplemental text scan misclassified two comments beginning with
“constant”. The replacement audit of elaborated declarations passed separately.
The final combined hosted rerun was canceled. These outcomes do not constitute
a completed successful run of the entire replacement workflow.
Nanoda 0.3.2 failed to parse the export format. The recorded compatible Nanoda
revision is the one specified in [VERIFICATION.md](VERIFICATION.md).

[Evidence copies](verification/evidence/index.json) record original and public
copy hashes. Host paths and source-history identifiers have been removed from
selected excerpts. Verdicts, exit statuses and limitations are retained.

## Package checks, 10 December 2026

Lightweight checks establish lexical source preservation, pinned dependencies,
local import completeness, exact challenge/solution signatures, the isolated
challenge placeholders, file inventory and hashes, documentation links,
and the absence of excluded material. They include shell syntax checks.
These source-package checks are supplemented by the clean-checkout compilation below.


## Clean-checkout verification, 10 December 2026

The tested source commit is `32524e214a2602e4713afa7a4f1f903e81e9ab47`.
It contains the reviewed mathematical snapshot and was cloned into a fresh
isolated Linux x86-64 checkout with no project build outputs.
All 335 production source files and the solution interfaces were compiled from source.
The required QICLean ports were supplied by the package itself.
Public dependencies were fetched at the lockfile revisions, and the standard public
Mathlib cache supplied 3,330 dependency artifacts. No companion checkout or
previous project build output was used.

The environment used Linux kernel 6.18.64, Lean 4.24.0
(release commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`),
Python 3.12.14 and a two-CPU affinity limit with `LEAN_NUM_THREADS=2`.
The command was `bash scripts/verify.sh`.

| Check | Outcome |
| --- | --- |
| Source, inventory, dependency and statement checks | Exit 0 |
| Ordinary `lake build` | Exit 0, 3,681 jobs |
| `lake build Solution CorrectedOrthogonal.Solution` | Exit 0 |
| `lake env lean verification/Check.lean` | Exit 0, all twelve explicit theorem types consumed |
| Twelve transitive axiom reports | Only `propext`, `Classical.choice` and `Quot.sound` |
| `lake env lean comparators/ProductionProbe.lean` | Exit 0 |

The initial dependency-cache request exited 1 because the default cache directory
was read-only. A retry using a task-local `XDG_CACHE_HOME` exited 0.

The historical evidence copies retain their original outcomes. Their fourteen
recorded hashes and the executable-token correspondence for the 342 existing
production and comparison source files were checked against this source.
The build compiles the packaged exact-type consumer introduced during release preparation.
No new Comparator, export/kernel replay or Nanoda campaign was run.
Compilation establishes acceptance of the recorded Lean interfaces. The
mathematical scope and corrections remain as stated in
[CORRESPONDENCE.md](CORRESPONDENCE.md) and [CORRECTIONS.md](CORRECTIONS.md).

[Build log](verification/evidence/clean-build-20261210.log) and
[structured results](verification/evidence/clean-build-20261210.json)
record this run separately from historical verification.
The later evidence/report commit changes documentation and file inventories only;
mathematical source, checking scripts and build inputs are identical to the tested commit.
