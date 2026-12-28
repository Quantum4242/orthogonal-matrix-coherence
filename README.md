# Sharp Entrywise Bounds for Real Orthogonal Matrices

Anonymous AI-assisted research manuscript, 27 December 2026. [中文说明](README.zh-CN.md) · [Releases](https://github.com/Quantum4242/orthogonal-matrix-coherence/releases) · [CI](https://github.com/Quantum4242/orthogonal-matrix-coherence/actions/workflows/verify.yml)

**Prior-work correction (29 December 2026).** After release we located [Lluis Eriksson’s 27 November 2026 preprint](https://airr.science/papers/ARR-2026-5Y9MGC61VC8XTT4G/versions/v1/), whose Theorems 1–2 already state the core even-order bound and conference-matrix rigidity, and the basic odd-order bound and its equality obstruction. These overlapping results are independent rederivations, not claims of priority. Our matrix-level Lean formalization and additional applications are retained; priority of the additional refinements has not been established. [Full attribution notice](ATTRIBUTION.md).

For a real orthogonal matrix of order n, let u(n) be the minimum possible largest absolute entry. We give an independent proof of the previously reported result that for n = 2 modulo 4, n ≥ 6, u(n) ≥ 1/√(n−1). Equality holds exactly when a symmetric conference matrix of that order exists; all matrices attaining this lower bound are equivalent to normalized conference matrices. The result gives the exact value at every Paley conference order, and yields further odd-order and bipartite quantum-walk inequalities.

- English: [full manuscript (PDF)](paper/main.pdf) and [LaTeX source](paper/main.tex)
- 中文：[完整论文（PDF）](paper/main.zh-CN.pdf) 与 [LaTeX 源码](paper/main.zh-CN.tex)
- [Lean proof](Lean/Coherence.lean): global coherence lower bound `OrthogonalCoherence.conference_coherence_lower` compiled locally in Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; official `leanchecker` replay exit 0; only standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- [Local verification](verification/local-audit.txt); [fresh replay script](scripts/verify-lean.sh). The full equality rigidity and equivalence are certified by `Lean/Rigidity.lean` and `Lean/Conference.lean`, including signed normalization and extraction, and the basic odd-order bound is certified. The odd-order equality, additional strengthened bounds and entropy consequences are given analytically. See the prior-work correction above.
- [Integer-arithmetic checks](reproduction/orthogonal-coherence-replay.mjs): sixteen Paley witnesses, 81,664 Gram entries, scalar checks and parity checks. The proof does not rely on enumeration.
- [Theorem-to-source crosswalk and reproduction guide](VERIFICATION.md) · [Provenance and literature](PROVENANCE.md).

## Scope and verification

| Result | Status |
| --- | --- |
| Global lower bound for n ≡ 2 (mod 4), n ≥ 6 | Lean-certified |
| Equality iff a symmetric conference matrix exists; signed-permutation rigidity | Lean-certified |
| Basic odd-order lower bound | Lean-certified |
| Classical Paley witnesses | Analytic, with exact finite-field checks |
| Odd-order equality and stronger odd-order lower bounds | Analytic |
| Bipartite quantum-walk deviation and sampling entropy bounds | Analytic |

All three Lean source modules (703 lines) are unchanged from [v1.0.0](https://github.com/Quantum4242/orthogonal-matrix-coherence/releases/tag/v1.0.0). The full original [clean GitHub replay](https://github.com/Quantum4242/orthogonal-matrix-coherence/actions/runs/52088708708) completed with eleven standard-only axiom reports. For exact reproduction, the archived sources and SHA-256 manifest are included in each release.

## Reproduce

```sh
sha256sum -c SHA256SUMS
node reproduction/orthogonal-coherence-replay.mjs
bash scripts/verify-lean.sh
```


Run `node reproduction/orthogonal-coherence-replay.mjs` and `bash scripts/verify-lean.sh` on an x86_64 Linux system with network access, curl, git, tar and zstd. The script creates a temporary fresh Mathlib checkout with pinned revision and checks the Lean theorem. A GitHub workflow independently replays all three modules and the exact arithmetic checks.

This is an anonymous independent proof and formalization note, with analytic applications; the overlapping theorems are not novel claims. AI assistance is disclosed in the manuscript. It has not received independent human peer review. No project-wide licence is granted. See [provenance](PROVENANCE.md) and [version history](CHANGELOG.md).
