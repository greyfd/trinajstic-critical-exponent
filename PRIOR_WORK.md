# Prior work and scope of the search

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
