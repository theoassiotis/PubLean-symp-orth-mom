# Reproducing the checks

Use Lean 4.24.0 and the pins in [DEPENDENCIES.md](DEPENDENCIES.md).
Python 3.11 or later runs the lightweight inventory, lexical, import,
statement and dependency checks.

```sh
python3 verification/check.py
```

Build and consume the exact types with the declaration audit using

```sh
bash scripts/verify.sh
```

For sandboxed comparison, use a fresh Linux x86-64 checkout, an unprivileged
account and usable Landlock.

```sh
bash scripts/verify-comparator.sh
```

The script obtains Comparator `97ef939c9fe3f8abf93e4adb654517476da7a66f`,
lean4export `f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd`,
and lean4checker `da26eb05e9959402afcb9bd6dfe5dc4f700f70d6`.
It checks the Landrun 0.2.0 binary hash and applies the
[transport patch](comparators/landrun-argv.patch) preserving the exporter
argument separator and requiring sandbox success.
Two bundles cover twelve results. Intentional placeholders occur only in
the two designated `Challenge.lean` files.

`BK_COMPARATOR_CPUS` sets the default two-CPU limit.
`BK_COMPARATOR_EVIDENCE` selects the log directory.
`BK_LEAN_BIN` selects an existing matching toolchain.
`BK_NANODA=1` additionally builds Nanoda at
`8d68231443e6b5f859697822f4e5915f0a19258f` with Rust 1.90.0 and locked dependencies.
Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Check.lean](verification/Check.lean) consumes twelve explicit types.
[ProductionProbe.lean](comparators/ProductionProbe.lean) checks project declarations
for proof placeholders and added axioms.
The [report](VERIFICATION_REPORT.md) distinguishes historical and current checks.
