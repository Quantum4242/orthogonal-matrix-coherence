# Verification and reproducibility

This release contains three project Lean modules, 703 source lines, an exact arithmetic replay and two complete manuscripts. The English and Chinese manuscripts give the same theorem statements and proofs, with eight references. Neither manuscript claims independent human peer review. The Chinese manuscript is a translation of the English one, not a new mathematical result. The attribution correction in v1.1.1 changes bibliographic and framing material only; the overlapping theorems are explicitly credited to earlier work by Eriksson (2026-11-27). See [ATTRIBUTION.md](ATTRIBUTION.md).

## Theorem-to-source crosswalk

| Manuscript result | Source | Status |
| --- | --- | --- |
| Lemma 1, two-row sign deficit | [Coherence.lean](Lean/Coherence.lean), `pair_deficit`; [Rigidity.lean](Lean/Rigidity.lean), `pair_rigidity` | Lean-certified |
| Theorem 1, global entrywise lower bound | [Coherence.lean](Lean/Coherence.lean), `conference_coherence_lower` | Lean-certified |
| Theorem 1, equality zero pattern | [Rigidity.lean](Lean/Rigidity.lean), `scaled_rigidity`, `conference_zero_pattern` | Lean-certified |
| Theorem 1, all extremizers and converse | [Conference.lean](Lean/Conference.lean), `conference_equality_rigidity`, `conference_equality_iff`, `conference_attains` | Lean-certified |
| Corollary 1, classical Paley construction and exact values | Both manuscripts, [integer replay](reproduction/orthogonal-coherence-replay.mjs) | Analytic proof, 16 explicit witnesses tested |
| Theorem 2, basic odd-order lower bound | [Rigidity.lean](Lean/Rigidity.lean), `odd_coherence_lower` | Lean-certified |
| Theorem 2, odd-order equality and strengthened bound | Both manuscripts | Analytic |
| Section 5, bipartite global deviation and sampling entropy | Both manuscripts | Analytic |

The three Lean files are byte-identical to the first release. The [v1.0.0 full replay](https://github.com/Quantum4242/orthogonal-matrix-coherence/actions/runs/52088708708) and [v1.0.1 full replay](https://github.com/Quantum4242/orthogonal-matrix-coherence/actions/runs/52091137705) succeeded. The current workflow independently checks the SHA-256 manifest, exact arithmetic and the three project modules with the official checker.

## Reproduce

From the repository root, on Linux x86_64 with Node.js, curl, git, tar and zstd:

```sh
sha256sum -c SHA256SUMS
node reproduction/orthogonal-coherence-replay.mjs
bash scripts/verify-lean.sh
```

The Lean script pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It compiles the project modules without reuse of project proof objects and performs official `leanchecker --verbose` replay. It uses the standard Mathlib dependency cache (not a rebuild of Mathlib itself). Eleven printed theorem axiom reports are restricted to `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `admit`, `native_decide` or new axiom is used. See [local log](verification/lean-compile.log) and [arithmetic log](verification/arithmetic-replay.log).

## Manuscripts

- English: [PDF](paper/main.pdf), [LaTeX](paper/main.tex). Build twice using pdflatex.
- Simplified Chinese: [PDF](paper/main.zh-CN.pdf), [LaTeX](paper/main.zh-CN.tex). Build twice using xelatex with Noto Serif CJK SC, Noto Sans CJK SC and Latin Modern Mono installed.

The proofs, references and AI-use declaration are included in each complete paper; no separate proof supplement is necessary. A conventional full source archive is provided automatically by GitHub at every release. The original publications are not overwritten.
