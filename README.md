# Separated Euclidean distances in five dimensions

John Tripodo · [ORCID 0009-0006-9180-4953](https://orcid.org/0009-0006-9180-4953)

For every sufficiently large prescribed integer *n*, there is a set of exactly *n* points in five-dimensional Euclidean space with diameter less than 0.85182 *n*². Every edge has length greater than one, and the lengths of every two distinct unordered edges differ by more than one.

| Coordinates | Diameter bound | Verification |
| --- | --- | --- |
| Real coordinates in ℝ⁵ | < 0.85182 *n*² | Written proof and exact rational numerical estimates |
| Fixed grid of mesh 10⁻⁶ in ℝ⁵ | ≤ 0.85369 *n*² | Written proof and Lean 4 |
| Fixed grid of mesh 1/27 in ℝ⁵ | ≤ 0.996 *n*² | Written proof and Lean 4 |

## Read and reproduce the result

- [Read the paper (PDF)](downloads/erdos670-r5.pdf) or [download the TeX manuscript](downloads/erdos670-r5-hexagon.zip).
- [Download the numerical checkers and reproduction instructions](downloads/erdos670-r5-reproducibility.zip). The three Python programs use exact rational arithmetic and the standard library.
- [Browse the Lean companion and its rebuild instructions](lean/README.md) or [download the standalone companion ZIP](downloads/erdos670-r5-lean.zip). The public grid statements are in [R5PublicStatement.lean](lean/R5PublicStatement.lean). The pinned replay covers 65 modules and 14 axiom reports.
- From the root of a checkout, run `sha256sum -c SHA256SUMS` to verify the published files. Each downloadable companion also includes its own source manifest.

The earlier 29-dimensional result appears in [*Separated distances in fixed dimension*](https://hexagonmath.org/2610.00254v2) and has its own [Lean companion](https://github.com/jjtripodo-lgtm/erdos-670-r29).

## AI disclosure

The author reports human understanding of no parts of the work. The manuscript text is primarily AI-generated. OpenAI ChatGPT and Codex assisted with mathematical exploration, proof development, formalization, arithmetic checks, adversarial reading and manuscript preparation. An earlier replay of the Lean source used Anthropic Claude. Separate AI reader passes and machine checks are described in the manuscript and the companion documentation.

## License and attribution

© 2026 John Tripodo. The manuscript, its TeX source and accompanying written material use [Creative Commons Attribution 4.0 International](LICENSE-PAPER). The original Lean proofs, verification software and associated software documentation use the [MIT License](LICENSE). The Singer port retains Ho Boon Suan’s MIT notice. The PrimeNumberTheoremAnd modules and material adapted from Formal Conjectures retain their Apache-2.0 terms. The [companion notices](lean/README.md#source-and-attribution) identify the upstream sources and adaptations.
