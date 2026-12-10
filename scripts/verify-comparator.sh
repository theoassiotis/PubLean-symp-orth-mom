#!/usr/bin/env bash
# Run from a dedicated Linux checkout with no prebuilt project modules.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
evidence=$(realpath -m "${BK_COMPARATOR_EVIDENCE:-$root/.lake/comparator-evidence}")
mkdir -p "$evidence"
exec > >(tee "$evidence/run.log") 2>&1
tools_dir=
finish() {
  local status=$?
  if [[ -n $tools_dir ]]; then
    rm -rf -- "$tools_dir" || true
  fi
  printf 'Verification exit status: %s\n' "$status"
  exit "$status"
}
trap finish EXIT

comparator_rev=97ef939c9fe3f8abf93e4adb654517476da7a66f
export_rev=f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd
checker_rev=da26eb05e9959402afcb9bd6dfe5dc4f700f70d6
landrun_sha=2738aa171a83246d98a24ef8afa756512b1f013b6ca7dcc95313276f8d41a8d6
lean_sha=b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec
lean_commit=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
nanoda_rev=8d68231443e6b5f859697822f4e5915f0a19258f

step() {
  local name=$1 status=0
  shift
  printf '\n[%s] ' "$name"
  printf '%q ' "$@"
  printf '\n'
  "$@" || status=$?
  printf '[%s] exit %s\n' "$name" "$status"
  return "$status"
}

download() {
  local url=$1 path=$2 digest=$3
  curl --fail --location --silent --show-error --retry 3 "$url" -o "$path" &&
    printf '%s  %s\n' "$digest" "$path" | sha256sum --check
}

checkout_public() {
  local repo=$1 path=$2 rev=$3
  git init -q "$path" &&
    git -C "$path" fetch -q --depth 1 "$repo" "$rev" &&
    git -C "$path" -c advice.detachedHead=false checkout -q --detach FETCH_HEAD &&
    [[ $(git -C "$path" rev-parse HEAD) == "$rev" ]]
}

[[ $(uname -s)/$(uname -m) == Linux/x86_64 && $(id -u) != 0 ]]
[[ ! -e .lake/build ]] || {
  echo 'Use a fresh checkout with its own Lake build directory.'
  exit 2
}
step source-snapshot python3 verification/check.py
uname -srvm
sha256sum lean-toolchain lake-manifest.json verification/source.json \
  comparators/{,CorrectedOrthogonal/}{Challenge.lean,Solution.lean,ComparatorObjects.lean,comparator.json} \
  comparators/landrun-argv.patch comparators/ProductionProbe.lean

# Restrict Lake, Comparator and their children to a bounded number of available CPUs.
cpu_set=$(python3 - "${BK_COMPARATOR_CPUS:-2}" <<'PY'
import os
import sys
limit = int(sys.argv[1])
if limit < 1:
    raise SystemExit("BK_COMPARATOR_CPUS must be positive")
print(",".join(str(cpu) for cpu in sorted(os.sched_getaffinity(0))[:limit]))
PY
)
export LEAN_NUM_THREADS=$(awk -F, '{print NF}' <<< "$cpu_set")
limited=(taskset -c "$cpu_set")
printf 'CPU affinity: %s\n' "$cpu_set"

tools_dir=$(mktemp -d "${RUNNER_TEMP:-/tmp}/bk-comparator.XXXXXXXX")
chmod 700 "$tools_dir"
mkdir "$tools_dir/bin" "$tools_dir/allowed"
export PATH="$tools_dir/bin:$PATH"

step landrun-download download \
  https://github.com/Zouuup/landrun/releases/download/v0.2.0/landrun-linux-amd64 \
  "$tools_dir/bin/landrun" "$landrun_sha"
chmod +x "$tools_dir/bin/landrun"
step landrun-version landrun --version
# No --best-effort here. A missing Landlock rule must fail closed. Also
# exercise both a permitted write and a denied write on the same filesystem.
step landlock-probe landrun --log-level info --ro / --rwx "$tools_dir/allowed" --ldd --add-exec -- \
  /bin/sh -c '
    echo allowed > "$1/allowed/marker" && test -s "$1/allowed/marker" || exit 1
    if (echo forbidden > "$1/forbidden"); then exit 2; fi
    test ! -e "$1/forbidden"
  ' sh "$tools_dir"

if [[ -n ${BK_LEAN_BIN:-} ]]; then
  export PATH="$(realpath "$BK_LEAN_BIN"):$PATH"
else
  step lean-download download \
    https://github.com/leanprover/lean4/releases/download/v4.24.0/lean-4.24.0-linux.tar.zst \
    "$tools_dir/lean.tar.zst" "$lean_sha"
  tar --use-compress-program=unzstd -xf "$tools_dir/lean.tar.zst" -C "$tools_dir"
  rm "$tools_dir/lean.tar.zst"
  export PATH="$tools_dir/lean-4.24.0-linux/bin:$PATH"
fi
step lean-version lean --version
[[ $(lean --version) == *"version 4.24.0"*"$lean_commit"* ]]

comparator="$tools_dir/Comparator"
step comparator-source checkout_public https://github.com/leanprover/comparator.git "$comparator" "$comparator_rev"
(
  cd "$comparator"
  # Landrun 0.2 needs an explicit command delimiter to preserve lean4export's
  # own delimiter. Also require every invocation to sandbox successfully.
  step comparator-landrun-adapter git apply --unidiff-zero "$root/comparators/landrun-argv.patch"
  step comparator-build "${limited[@]}" lake build comparator lean4export lean4checker
  [[ $(git -C .lake/packages/lean4export rev-parse HEAD) == "$export_rev" ]]
  [[ $(git -C .lake/packages/lean4checker rev-parse HEAD) == "$checker_rev" ]]
  printf 'Comparator: %s\nlean4export: %s\nlean4checker: %s\n' "$comparator_rev" "$export_rev" "$checker_rev"
)
export PATH="$comparator/.lake/build/bin:$comparator/.lake/packages/lean4export/.lake/build/bin:$PATH"

# Mathlib cache is optional and fetched before the sandboxed Lake invocations.
# Only import roots referenced by the production and comparison libraries.
step project-dependencies "${limited[@]}" lake env true
if [[ ${BK_MATHLIB_CACHE:-1} == 1 ]]; then
  mapfile -t mathlib_roots < <(
    python3 - <<'ROOTS' | awk '{print $2}' | sort -u
from pathlib import Path
import re
paths = [Path("BaileyKeating.lean"), *Path("BaileyKeating").rglob("*.lean"), *Path("comparators").rglob("*.lean")]
for path in paths:
    for name in re.findall(r"^import (Mathlib(?:\.[^\s]+)?)", path.read_text(), re.M):
        print("import", name)
ROOTS
  )
  export USE_FRO_CACHE=1
  step mathlib-cache "${limited[@]}" lake exe cache get "${mathlib_roots[@]}"
fi

step dependency-pins python3 - <<'PY'
import json
from pathlib import Path
import subprocess

pins = json.loads(Path("verification/source.json").read_text())
manifest = json.loads(Path("lake-manifest.json").read_text())
assert manifest["packages"] == pins["external_packages"], "Package pins differ"
for package in manifest["packages"]:
    name, expected = package["name"], package["rev"]
    actual = subprocess.check_output(
        ["git", "-C", str(Path(manifest["packagesDir"]) / name), "rev-parse", "HEAD"], text=True
    ).strip()
    if actual != expected:
        raise SystemExit(f"{name}: expected {expected}, got {actual}")
    subprocess.run(["git", "-C", str(Path(manifest["packagesDir"]) / name), "diff", "--quiet", "HEAD"], check=True)
    print(f"{name} {actual}")
PY

if [[ ${BK_NANODA:-0} == 1 ]]; then
  step nanoda-source checkout_public https://github.com/ammkrn/nanoda_lib.git "$tools_dir/nanoda" "$nanoda_rev"
  (
    cd "$tools_dir/nanoda"
    printf 'Nanoda: %s\n' "$nanoda_rev"
    step nanoda-build "${limited[@]}" cargo +1.90.0 build --locked --release --jobs "$LEAN_NUM_THREADS"
  )
  export PATH="$tools_dir/nanoda/target/release:$PATH"
fi

# The first Challenge and Solution compilations take place inside Comparator.
# Log Landrun diagnostics for the host as well as the strict probe above.
for bundle in main corrected-orthogonal; do
  bundle_evidence="$evidence/$bundle"
  mkdir -p "$bundle_evidence"
  bundle_dir=comparators
  if [[ $bundle == corrected-orthogonal ]]; then
    bundle_dir=comparators/CorrectedOrthogonal
  fi
  python3 - "$bundle_dir" "$bundle_evidence" "${BK_NANODA:-0}" <<'PYTHON'
import json
from pathlib import Path
import sys

bundle = Path(sys.argv[1])
evidence = Path(sys.argv[2])
config = json.loads((bundle / "comparator.json").read_text())
config["enable_nanoda"] = sys.argv[3] == "1"
(evidence / "config.json").write_text(json.dumps(config, indent=2) + "\n")
(evidence / "Probe.lean").write_text(f'import {config["solution_module"]}\n' + "".join(
    f"#check {name}\n#print axioms {name}\n" for name in config["theorem_names"]
))
(evidence / "Imports.lean").write_text(f'import {config["challenge_module"]}\n' + """
open Lean Elab Command in
run_cmd do
  for mod in (← getEnv).allImportedModuleNames do
    if mod.getRoot == `BaileyKeating then
      logInfo m!"{mod}"
""")
PYTHON
  export LANDRUN_LOG_LEVEL=info
  step "comparator-$bundle" "${limited[@]}" lake env comparator "$bundle_evidence/config.json" |
    tee "$bundle_evidence/comparator.log"
  unset LANDRUN_LOG_LEVEL
  solution_module=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["solution_module"])' "$bundle_evidence/config.json")
  step "lean-replay-$bundle" "${limited[@]}" lake env \
    "$comparator/.lake/packages/lean4checker/.lake/build/bin/lean4checker" "$solution_module"
  step "solution-probe-$bundle" "${limited[@]}" lake env lean "$bundle_evidence/Probe.lean" |
    tee "$bundle_evidence/solution-probe.log"
  step "challenge-imports-$bundle" "${limited[@]}" lake env lean "$bundle_evidence/Imports.lean" |
    tee "$bundle_evidence/challenge-imports.log"
done
step project-build "${limited[@]}" lake build | tee "$evidence/project-build.log"

step production-declaration-audit "${limited[@]}" lake env lean comparators/ProductionProbe.lean |
  tee "$evidence/production-declaration-audit.log"
