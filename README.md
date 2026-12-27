# Sharp Entrywise Bounds for Real Orthogonal Matrices

Anonymous AI-assisted research manuscript, 27 December 2026.

For a real orthogonal matrix of order n, let u(n) be the minimum possible largest absolute entry. We prove that for n = 2 modulo 4, n ≥ 6, u(n) ≥ 1/√(n−1). Equality holds exactly when a symmetric conference matrix of that order exists; all minimizers are equivalent to normalized conference matrices. The result gives the exact value at every Paley conference order, and yields further odd-order and bipartite quantum-walk inequalities.

- [Manuscript (PDF)](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Lean proof](Lean/Coherence.lean): global coherence lower bound `OrthogonalCoherence.conference_coherence_lower` compiled locally in Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; official `leanchecker` replay exit 0; only standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- [Local verification](verification/local-audit.txt); [fresh replay script](scripts/verify-lean.sh). The full equality rigidity and equivalence are certified by `Lean/Rigidity.lean` and `Lean/Conference.lean`, including signed normalization and extraction, and the basic odd-order bound is certified. The stronger odd-order equality and entropy consequences are given analytically.
- [Integer-arithmetic checks](reproduction/orthogonal-coherence-replay.mjs): sixteen Paley witnesses, 81,664 Gram entries, scalar checks and parity checks. The proof does not rely on enumeration.
- [Provenance and literature](PROVENANCE.md).

## Verification

Run `node reproduction/orthogonal-coherence-replay.mjs` and `bash scripts/verify-lean.sh` on an x86_64 Linux system with network access, curl, git, tar and zstd. The script creates a temporary fresh Mathlib checkout with pinned revision and checks the Lean theorem. A GitHub workflow independently replays all three modules and the exact arithmetic checks.

This is an anonymous research manuscript prepared for review. AI assistance is disclosed in the manuscript. It has not received independent human peer review. No project-wide licence is granted by this draft.
