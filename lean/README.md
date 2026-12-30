# Separated Euclidean distances in five dimensions

Lean 4 companion for the two fixed-grid bounds in the paper. Both theorems apply to every sufficiently large prescribed cardinality, and both require strict gap greater than one for any two distinct unordered non-diagonal edges.

| Public declaration in `Erdos670.R5Clipped` | Coordinate grid | Diameter cap |
|---|---:|---:|
| `r5_public_grid_million` | `(10⁻⁶ ℤ)⁵` | `0.85369 n²` |
| `r5_public_grid_27` | `((1/27) ℤ)⁵` | `0.996 n²` |

See `R5PublicStatement.lean`. These theorems return an actual finite subset of Euclidean five-space with cardinality `n`, the stated diameter and mesh, and every nonzero distance greater than one. The integer-certificate endpoint is `r5_eventually_integer_certificate`. The paper's improved real-coordinate coefficient `0.85182` uses a separate written proof with seed A. The formalized seed B yields the two bounds above.

## Standard Lake build (for automated indexers)

The repository checkout also provides a conventional Lake library targeting all 65 original proof modules, with the same pinned compiler and Mathlib revision/transitive dependencies as the script replay. From `lean/`, run:

```bash
lake exe cache get
lake build
```

This builds the unchanged sources, including both public statements, with trust level zero and warnings as errors. The explicit `verify.sh` replay below remains the authoritative original release workflow for checking the complete 14-declaration axiom report and source identities, alongside the integer checker. The archived standalone ZIP remains the original release; the Lake interface is additive to this checkout.

## Rebuild

Use Git, Bash, Python 3, and Lean/Lake `v4.31.0-rc1`. With Elan, run `elan toolchain install leanprover/lean4:v4.31.0-rc1` and `export ELAN_TOOLCHAIN=leanprover/lean4:v4.31.0-rc1` in the shell used for the build. Alternatively, put the exact release's `bin` directory first on `PATH`. This keeps the compiler pinned when the verifier moves into its temporary directory. Check that `lean --version` reports compiler commit `fd009949156901e6cf15b6d9bf1122294b8e697a`. The official Linux x86-64 Lean archive used in the replay has SHA-256 `055f1780f20f9774bbe270d5d4cf7561fb26ee6734c0917ba6cfb867e33cb99e`.

From this directory, prepare the exact Mathlib checkout and fetch the official cache for the external import closure:

```bash
set -euo pipefail
mathlib_dir="$(mktemp -d)/mathlib4"
git init "$mathlib_dir"
git -C "$mathlib_dir" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$mathlib_dir" fetch --depth 1 origin 0ed37c9258f123a2c76a2175596f75c2bd50f941
git -C "$mathlib_dir" checkout --detach FETCH_HEAD
cmp "$mathlib_dir/lake-manifest.json" MATHLIB-PINNED-MANIFEST.json
mapfile -t mathlib_imports < MATHLIB-IMPORTS.txt
(cd "$mathlib_dir" && lake exe cache get "${mathlib_imports[@]}")
sha256sum -c SOURCE-SHA256SUMS.txt
bash verify.sh "$mathlib_dir"
python3 verify_integer_grid.py --self-test
python3 check_axiom_policy.py
```

The verifier builds all 64 proof and vendored modules and the public adapter module from source in an empty directory with `--trust=0` and warnings treated as errors. It requires all 14 expected reports to list only `propext`, `Classical.choice`, and `Quot.sound`. The external Mathlib objects come from the pinned official cache. Runtime, dependency pins, and the exact build output are recorded alongside the source.

## Statement correspondence

The adapters project the mesh, cardinality, diameter, and strict comparisons from the two Euclidean `GridCloud` endpoints. An eventual quantifier on natural numbers is equivalent to a single threshold beyond which every cardinality is covered. In the comparison clause, `s(a,b)` denotes the unordered pair of the two distinct vertices. The inequality is between their physical Euclidean lengths, with no normalization of the distances in the conclusion. Mesh membership is expressed by the existence of an integer `z` with `Q * v i = z` in every coordinate. `Metric.diam` is the diameter of the finite set itself.

The integer checker accepts a JSON object giving the dimension `d`, denominator `q`, rational coefficient `cap` as a numerator/denominator pair, and `points` as rows of integer coordinate numerators. Run `python3 verify_integer_grid.py examples/grid27.json` to check a small example. Run `python3 verify_integer_grid.py --self-test` to replay the control suite.

## Source and attribution

`SOURCE_GIT_BLOBS_ORIGINAL.tsv` records the original 64-module closure and third-party source identities. `SOURCE_GIT_BLOBS.tsv` records the release inputs, including the public adapter module. The two small patches document the reversible differences in the original closure. One changes two uses of `ring` to `ring_nf`. The other adds an attribution notice and leaves the Lean proof text intact.

- The Singer proof is derived from [Ho Boon Suan's Lean formalization](https://github.com/boonsuan/erdos670/tree/c053b2580e0cf7e74c8d905f96feb101061612a3) at commit `c053b2580e0cf7e74c8d905f96feb101061612a3`. The port narrows imports and makes compatibility changes. The upstream MIT license and copyright notice are in `DiameterConstruction/LICENSE`.
- Six modules derive from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/efed0f9ec8f4bceb69f1ca1ae8c8ffa07dced887) at commit `efed0f9ec8f4bceb69f1ca1ae8c8ffa07dced887`. Four are unchanged. The `SmoothExistence` and `Wiener` ports carry modification notices. The upstream Apache-2.0 text is in `LICENSE_PNT_APACHE.txt`. The `PNT_PROVENANCE.txt` record identifies the original port before the additional notice in this export.
- The problem signature and separation predicate in `R5FCSourceTie.lean` are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/2f91d251c07fbbaf9435166d47c11e884a08a6cf/FormalConjectures/ErdosProblems/670.lean), copyright 2026 The Formal Conjectures Authors. This file carries the upstream attribution and an adaptation notice. Its Apache-2.0 terms are reproduced in `LICENSE_FORMAL_CONJECTURES_APACHE.txt`.

The original Lean proofs, verification software and associated software documentation are copyright © 2026 John Tripodo and licensed under the [MIT License](LICENSE), subject to the component notices above. The separate manuscript, *Separated Euclidean distances in five dimensions*, is by [John Tripodo](https://orcid.org/0009-0006-9180-4953) and is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

AI assistance was used for proof development, formalization, checking, and preparation of this companion.
