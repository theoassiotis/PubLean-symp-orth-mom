#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
lake build
lake build Solution CorrectedOrthogonal.Solution
lake env lean verification/Check.lean
lake env lean comparators/ProductionProbe.lean
