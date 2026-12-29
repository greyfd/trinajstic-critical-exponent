#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Fetch only the Mathlib modules imported by this project and their dependencies.
awk '/^import Mathlib\./ {print $2}' StarThreshold.lean StarThreshold/*.lean Verify.lean |
  sort -u | xargs lake exe cache get

LEAN_NUM_THREADS=2 lake --wfail build
lake env lean -j2 -DwarningAsError=true Verify.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v StarThreshold
