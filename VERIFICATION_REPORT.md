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
No fresh clean build, Comparator run or proof-export/kernel replay was
performed on this packaged snapshot.
