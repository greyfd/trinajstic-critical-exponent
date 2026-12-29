# Proof development history

Greyson Dobbels initiated the project on 29 December 2026. The [AI disclosure](README.md#research-provenance) describes who did what.
The times below are UTC on that date. They record saved work, not independent evidence of priority.

## From the growth question to the second-order term

[Pacheco, Ponciano and Dantas](https://arxiv.org/pdf/2612.29822v1#page=19) asked for the asymptotic order of the critical exponent αₙ.
Their Proposition 15 gives an upper bound on the leading term.

The first saved argument already contained the correction **αₙ² − log₂ n → log₂ e**.
During the literature search, a DeepSeek agent found an earlier [Proof Ledger manuscript](https://github.com/vinnor/proof-ledger/blob/0029c5bf40b4a8aa8173ca780ddec0119fb81878/conjectures/pacheco-ponciano-dantas-tree-critical-exponent/paper.tex) dated 21 December.
It gives the leading term, αₙ / √(log₂ n) → 1, and explicitly leaves the next term undetermined.
The revised draft credits that result and focuses on the correction. See [prior work and search limits](README.md#prior-work-and-scope-of-the-search).

## Before the first public proof commit

The times below come from local snapshots of the shared workspace. Some drafts were incomplete. The public Git history starts later.

| Saved at | What the snapshot contains |
| --- | --- |
| 06:39 | The first written argument, using a centroid branch for one bound and a balanced double broom for the other. |
| 06:42 | The revised statement distinguishing the correction from the known leading term. |
| 07:00 | A conditional Lean theorem with two hypotheses: `CentroidReduction` and `BroomReduction`. |
| 07:11 | The centroid argument, including the proof that the selected pairs are distinct. Only `BroomReduction` remains. |
| 17:07 | The double-broom construction and distance counts discharge the last hypothesis of `second_order`. |
| 17:15 | The transition theorem, both asymptotic forms and a statement using graph distances directly. |

## Public record and subsequent review

- [First proof commit](https://github.com/greyfd/trinajstic-critical-exponent/commit/d61c987a3e812950d2bec443589f441b2246f2a2) includes the Lean library, the note, the integer checks and the automatic axiom audit.
- [Verification workflow](https://github.com/greyfd/trinajstic-critical-exponent/commit/758df21fb002e1ec611191260e8b7b5af705b936) runs the build, audit and kernel replay on GitHub.
- [Release v1.0.0](https://github.com/greyfd/trinajstic-critical-exponent/releases/tag/v1.0.0) contains the four-page note at [commit `edfb569`](https://github.com/greyfd/trinajstic-critical-exponent/commit/edfb569f31a7c109a3453e93a476b1aa9ec0f261). The [verification run](https://github.com/greyfd/trinajstic-critical-exponent/actions/runs/52576366728) passed.
- A DeepSeek agent then reviewed the PDF without consulting the Lean proof. This was an AI review, not human peer review.
- [Release v1.0.1](https://github.com/greyfd/trinajstic-critical-exponent/releases/tag/v1.0.1) expands the pair counts, integral estimate and final bounds in a five-page note. It adds citation metadata and the Apache 2.0 license. The theorem and Lean sources are unchanged.

## Original records

A separate private archive preserves 69 visible messages from the main conversation and 14 delegated sessions through the manuscript revision.
It also contains 110 file-change records, selected search queries and a restorable Git bundle with 42 local checkpoints.
The export excludes credentials and shell logs. The public repository does not include the private conversations or workspace snapshots.

The SHA-256 digest of the archive's `SHA256SUMS` file is:

```text
7d4358a140b3812a7791d59a467f2e87de0f06143c96cbea1a8b60f6f9a19ace
```

To check a private copy, run `shasum -a 256 SHA256SUMS` in the archive directory and compare the result with the digest above.
Then run `shasum -a 256 -c SHA256SUMS` to check each file. These checks verify file integrity, not authorship or priority.
