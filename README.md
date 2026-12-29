# The critical exponent of the general Trinajstić index

[Five-page proof (PDF)](threshold.pdf) · [Statement from graph distances](Verify.lean) · [Main theorems](StarThreshold.lean) · [Typst source](threshold.typ)

When does the star cease to be the unique minimizer of the general Trinajstić index among trees on *n* vertices?
This repository contains a Lean 4 proof of the threshold's second-order term, a research note and scripts to verify the result.

For each unordered pair of distinct vertices, count how many vertices are strictly closer to each endpoint. Ignore ties.
Let Δ be the absolute difference between those counts. For *p* > 0, the general Trinajstić index sums Δᵖ over all pairs.
The star's index is (*n* − 1)(*n* − 2)ᵖ.

For *n* ≥ 4, let αₙ be the infimum of positive exponents at which some non-star tree ties or beats the star.

> **Theorem.** As *n* → ∞, the difference between the squared threshold and log₂ *n* approaches log₂ *e*.
>
> **αₙ² − log₂ *n* → log₂ *e* ≈ 1.442695**

Equivalently, writing *L* = log₂ *n*, we have √*L* · (αₙ − √*L*) → (log₂ *e*) / 2.
The result does not determine every finite threshold or classify all minimizing trees.

**Status:** Lean-checked research draft. No human peer review or claim of established priority. See [research provenance](#research-provenance).

## Why the constant appears

Test the exponent *p* = √(log₂ *n* + *c*) and set *q* = 2⁻ᵖ. Then *n* · *q*ᵖ = 2⁻ᶜ.
If a non-star competes, one branch at a centroid must contribute no more than its size to the normalized sum.
Pairs at distances one and two force many vertices in that branch to have large subtrees.
Almost all of them lie on one path. Longer pairs along that path impose a second cost.

Weighted AM–GM eliminates the unknown path length. The factor (1 + 1/*p*)ᵖ tends to *e*, forcing 1 ≥ *e* · 2⁻ᶜ.
For the reverse bound, take a path with about *nq*(1 + 1/*p*) vertices and attach equally many leaves at its two ends.
This tree beats the star for every fixed *c* > log₂ *e* and every sufficiently large *n*.

## Verify the proof

The project pins Lean and Mathlib to `v4.32.0`. Install [Elan](https://github.com/leanprover/elan) and run this command from the repository root:

```sh
./verify.sh
```

The [verification script](verify.sh) fetches the required Mathlib cache, builds with warnings as errors, audits seven results and replays the library through Lean's kernel.

`Verify.lean` states `distance_statement` directly in terms of graph distances, finite sums and the unnormalized star value.
The audit rejects dependencies on axioms other than `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker` replays all 25 library modules against their imports. It uses Lean's own kernel, not a separate proof system.

## Guide to the formalization

| Question | Where to look |
| --- | --- |
| What counts as a pair, tree, non-star or crossing? | [Index.lean](StarThreshold/Index.lean) |
| Why does the infimum give a tie? | [Star.lean](StarThreshold/Star.lean), [Transition.lean](StarThreshold/Transition.lean) and `eventual_transition` in [StarThreshold.lean](StarThreshold.lean) |
| Why are the charged pairs distinct? | [Paths.lean](StarThreshold/Paths.lean), [RowSum.lean](StarThreshold/RowSum.lean) and [Assemble.lean](StarThreshold/Assemble.lean) |
| Where do the branch estimates enter? | [Centroid.lean](StarThreshold/Centroid.lean) and [Lower.lean](StarThreshold/Lower.lean) |
| How is the double broom constructed and counted? | [Construction.lean](StarThreshold/Construction.lean), [Votes.lean](StarThreshold/Votes.lean), [BroomSum.lean](StarThreshold/BroomSum.lean) and [Competitor.lean](StarThreshold/Competitor.lean) |
| Where are the limits proved? | `second_order`, `leading_term` and `first_correction` in [StarThreshold.lean](StarThreshold.lean) |

The proof establishes the minimizer transition for all sufficiently large orders. It does not assume a published crossing theorem.
`IsTransition.eq_critical` identifies any threshold satisfying that transition with the infimum used here.

Optional independent integer checks: `uv run check_counts.py`.
These cover 985 unlabelled trees of orders 3 through 12, 56,763 vertex pairs, 1,254 centroid choices and 166 double brooms.
They test the counts, not the limit.

To regenerate the PDF:

```sh
uv run --no-project --with typst==0.15.2 python -c 'import typst; typst.compile("threshold.typ", output="threshold.pdf")'
```

## Research provenance

Greyson Dobbels initiated this project and requested a literature search, a solution to an open problem and formal verification.
OpenAI GPT-6.3 Astra selected the problem, developed the argument and wrote the manuscript.
GPT-6.3 Astra and DeepSeek V4.1 Flash 1214 agents wrote the Lean formalization.
The agents also searched for prior work and reviewed the argument. Their review does not replace independent human review.

The [proof development history](HISTORY.md) traces the first draft, the two Lean reductions, the public release and the subsequent AI review.

## Citation and license

[CITATION.cff](CITATION.cff) cites the released software under the project name and lists Greyson Dobbels as the contact.
For the revised five-page note and its verified Lean sources, cite:

> Trinajstić Critical Exponent Project (2026). *The second-order term for star minimization of the general Trinajstić index*.
> Lean 4 formalization, [version 1.0.1](https://github.com/greyfd/trinajstic-critical-exponent/releases/tag/v1.0.1).

For the original four-page note, cite [version 1.0.0](https://github.com/greyfd/trinajstic-critical-exponent/releases/tag/v1.0.0). The Lean proofs are identical in both releases.

The [Apache License 2.0](LICENSE) covers the project's original code, scripts, documentation and manuscript where copyright applies.
Third-party works and dependencies retain their own licenses.

## Prior work and scope of the search

Search date: 29 December 2026. The second-order question refines a growth problem. The original paper did not pose it as a named conjecture.

- [Wang, Lin and Zhang, *General Trinajstić Index*](https://hrcak.srce.hr/file/433082), journal article, online 15 April 2023. The authors introduce the power index and treat double brooms in Theorem 3.2. The Lean proof derives the relevant counts from distances.
- [Pacheco, Ponciano and Dantas, arXiv:2612.29822v1](https://arxiv.org/pdf/2612.29822#page=19), preprint, 18 December 2026. Theorem 14 proves the transition. Proposition 15 bounds the limit superior of αₙ / √(log₂ *n*) by one. Page 19 lists “establishing their asymptotic order of growth” as further research.
- [Proof Ledger, commit `0029c5b`](https://github.com/vinnor/proof-ledger/blob/0029c5bf40b4a8aa8173ca780ddec0119fb81878/conjectures/pacheco-ponciano-dantas-tree-critical-exponent/paper.tex), public manuscript, 21 December 2026. It gives the leading ratio limit of one. It concludes: “It determines neither exact finite thresholds nor a next-order term nor the shapes of minimizers at or above the crossing.” The leading term is therefore prior work.
- [LyLyTM, `trinajstic-lab`](https://github.com/LyLyTM/trinajstic-lab/blob/b6e4f5de41891b1de575fee0ff3dfabd4ef26bd9/README.md), numerical repository, 21 December 2026. It reports an “exhaustive unlabeled census to n=16” and numerical thresholds, not a proof of a second-order limit.
- [MathWorld](https://mathworld.wolfram.com/TrinajsticIndex.html), reference entry, accessed 29 December 2026. It reports that the ratio's supremum limit “is at most 1” and cites the original preprint.

The [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W7253787673) returned no citing works for the preprint.
The [citation query for Wang, Lin and Zhang](https://api.openalex.org/works?filter=cites:W4365934600) returned the preprint and a paper on Szeged indices.
The search also covered GitHub commits, issues, related terminology and multilingual web queries.
Semantic Scholar rate-limited requests, and the Zenodo search endpoint timed out.

No earlier determination of the correction was found in the sources checked. An unindexed or private result could predate this one.
Lean checks the mathematical statement, not publication priority.
