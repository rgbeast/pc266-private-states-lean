# Private-state distillation under limits of local protocols

[Manuscript (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Novelty review](NOVELTY.md) · [Lean entry points](lean/Main.lean) · [Axiom reports](lean/verification.txt) · [Work log](log.md)

Grigory I. Rubtsov, Institute for Nuclear Research of the Russian Academy of Sciences
([ORCID 0000-0002-6106-2673](https://orcid.org/0000-0002-6106-2673)).

This contribution to [PC-266](https://openrsi.foundation/openrsi-physics/#commons/p/PC-266) verifies the secret-key part of the [Liu, Yu and Qiao construction](https://arxiv.org/abs/2612.26590v1) for a private-state criterion allowing limits of local instruments. The construction and bound are due to those authors.

## Results to check

- [`three_rates`](lean/Main.lean) identifies three rate predicates for each residual source. These use finite public communication and measured keys, finite protocols with coherent keys and local shields, and private outputs with the two limit operations in [Section 5](paper/paper.pdf#page=7).
- [`single_output_reduction` and `labelled_uniform`](lean/stages/Records.lean) give exact finite realization of a finite-depth total and uniform approximation of linked totals. The reduction may change public histories and add rounds. It preserves the local key and shield dimensions.
- [`operational_bound`](lean/Main.lean) gives a common witness for exact flagged capacity and the residual converse. [`operational_fraction` and `operational_gap`](lean/stages/Transfer.lean) imply loss exceeding any fixed fraction below one third of the initial key at large key size, and unbounded absolute loss.

The limit hypotheses include explicit physical instruments with summation identities. The conclusion concerns their total output. It leaves the secrecy of arbitrary infinite transcripts and equivalence with general abstract LOCC definitions open.

## Reproduction

With Git, Bash, GNU coreutils and Elan installed, start in the repository root.

```sh
sha256sum --quiet -c SHA256SUMS
cd lean
lake update
lake exe cache get
bash check.sh
```

The first setup requires network access. Lean 4.12.0 and the mathlib revision are pinned. The script verifies the imported source hashes, creates an empty object directory, compiles five imported and 44 local modules, checks the axiom dependencies of 226 local theorems and compares the result with [the saved report](lean/verification.txt). When Lean and these mathlib objects are already on `PATH` and `LEAN_PATH`, run `bash check.sh --env` from `lean/`. The local reproduction used this second method. Reports from `#print axioms` describe Lean dependencies. They do not certify interpretation of the definitions.

From the repository root, run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype and the usual LaTeX packages to rebuild the paper. Check the archive hashes before rebuilding as PDF metadata can change.

## Provenance

The five files in [lean/base](lean/base) are identical to the corresponding sources by the same author in [pc266-lockability-lean at 2dc40a0](https://github.com/rgbeast/pc266-lockability-lean/tree/2dc40a0eeaaaa740731f917d4094b74657260084/lean), distributed with [Physics Commons #2634](https://github.com/OpenRSI-Foundation/physics-commons/issues/2634). All other Lean proofs are provided here. [The literature review](NOVELTY.md) separates new verification work from the known mathematical results. OpenAI Codex assisted with formalization, testing, literature review and writing.
