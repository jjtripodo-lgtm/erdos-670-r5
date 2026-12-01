#!/usr/bin/env bash
# Offline after fetching the pinned compiler and official mathlib artifact cache.
# Usage: bash verify.sh /absolute/path/to/mathlib4
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
math="$(cd "${1:?supply pinned Mathlib checkout}" && pwd)"
test "$(git -C "$math" rev-parse HEAD)" = 0ed37c9258f123a2c76a2175596f75c2bd50f941
lean --version | grep -F fd009949156901e6cf15b6d9bf1122294b8e697a
p="$(cd "$math" && env -u LEAN_PATH lake env printenv LEAN_PATH)"
b="$(mktemp -d)"
trap 'rm -rf "$b"' EXIT
mkdir -p "$b/DiameterConstruction"
python3 "$here/verify_sources.py"
cp "$here"/R5*.lean "$b/"
cp -r "$here/PrimeNumberTheoremAnd" "$b/"
cp "$here/DiameterConstruction/Singer.lean" "$b/DiameterConstruction/"
cd "$b"
export LEAN_PATH="$b:$p"
modules=(DiameterConstruction/Singer R5RankRegister R5CappedTranslation
  R5DifferenceSetClipping R5ClippedRows R5SingerSource R5ElementaryDiscrepancy
  R5WeakRankError R5WeakSurvivors R5SourcePackage R5CappedSelection R5ActualSelection
  R5ExponentialGeometry R5MetricTransfer
  R5ChartConcave R5TrigTaylor R5ChartMass R5NativeBands R5ChartPartition R5GridCounts
  R5Retention R5FullLabelSource
  R5ChartTaylor R5PerturbedWarp R5WarpBounds R5WarpInverse R5PhysicalChartJet
  R5WeakNormalJet R5CrossHalfSquare R5LocalProfile R5CrossProfile R5ScaleBudget
  R5LocalErrorAlgebra R5PhysicalCross R5WeakLocalFit R5StrongLocalFit
  R5LabelOrder R5SortedChart R5PhysicalRows R5ActualRegister R5RegisterKeys
  R5OccupiedProfiles R5OriginalEdges R5PrimePowerGeometry R5FCSourceTie
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics
  PrimeNumberTheoremAnd/Sobolev PrimeNumberTheoremAnd/SmoothExistence
  PrimeNumberTheoremAnd/Fourier PrimeNumberTheoremAnd/Wiener
  R5PrimePowerWindows R5AllCardinalities
  R5NativeSlack R5NativePointBounds R5UniformGrid R5CloudTransfer R5LatticeWitness
  R5IntegerCertificate R5IntegerReadback R5SortedVerifier R5AnyDimensionGrid R5FixedGridEquivalence R5GridAudit R5PublicStatement)
for mod in "${modules[@]}"; do
  echo "checking $mod"
  lean --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done | tee audit.log
python3 -I - <<'PY'
import re
from pathlib import Path
s = Path("audit.log").read_text()
lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s, re.S)
expected = set("""Erdos670.R5Clipped.normalized_native_budgets
Erdos670.R5Clipped.all_native_point_bounds
Erdos670.R5Clipped.radical_gap_iff_int
Erdos670.R5Clipped.round_index_cloud
Erdos670.R5Clipped.r5_eventually_grid_million
Erdos670.R5Clipped.r5_eventually_grid_27
Erdos670.R5Clipped.r5_eventually_integer_certificate
Erdos670.R5Clipped.exact_integer_grid_iff
Erdos670.R5Clipped.sorted_grid_chain_iff_all
Erdos670.R5Clipped.individual_of_unordered
Erdos670.R5Clipped.finite_lattice_transfer
Erdos670.R5Clipped.fixed_dimension_fc_negative_iff_integer
Erdos670.R5Clipped.r5_public_grid_million
Erdos670.R5Clipped.r5_public_grid_27""".splitlines())
if len(lines) != 14 or {name for name, _ in lines} != expected:
    raise SystemExit(f"Unexpected axiom report set: {lines}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, entries in lines:
    if {a.strip() for a in entries.split(",")} != allowed:
        raise SystemExit(f"Unexpected axiom set for {name}: {entries}")
print("14/14 axiom audits within propext, Classical.choice, Quot.sound.")
PY
echo "PASS: fixed denominator 10^6, diameter ≤.85369 n² and all strict gaps; denominator 27 gives .996 n². Finite arbitrary-dimension transfer and integer readback; public statement projections. No explicit all-n onset."
