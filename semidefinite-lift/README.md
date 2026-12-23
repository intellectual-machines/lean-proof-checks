# Independent Lean check: "An Exact Semidefinite Lift of a Nonspectrahedral Hyperbolicity Cone" (openai/math, family 095)

Status: main theorem fully proved with the manuscript's exact sizes (100 x 100 matrices, 307 auxiliary variables).
`#print axioms F095.main_theorem` -> [propext, Classical.choice, Quot.sound]. No `sorry`. Comparator passes.

Statement (`F095Challenge.lean`): the hyperbolicity cone K of the degree-20 polynomial
p(X,Z,y) = det((det X) Z - Phi_y(adj X)) on Sym^4 x Sym^4 x R^3, in direction (I,I,0), equals
{x | exists v in R^307, A x + B v is positive semidefinite} for linear maps A, B into symmetric 100 x 100 matrices.
The definitions of the polynomial and the cone are copied from openai/math
`lean/ComparatorChallenges/HyperbolicCones.lean`, so the statement is about the same set.

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7. Build: `lake exe cache get && lake build`.

| File | Manuscript item | Lines |
|---|---|---|
| F095/Defs.lean | definitions (from upstream) | 66 |
| F095/Upstream.lean | evaluation lemmas for the line polynomial (adapted from upstream, Apache 2.0) | 121 |
| F095/Spectral.lean | PSD iff characteristic roots real and nonnegative | 28 |
| F095/Gram.lean | angular Gram factorisation | 61 |
| F095/Pencil.lean | slice lemma | 278 |
| F095/MatchingCert.lean, Matching.lean | degree-two matching lemma | 467 |
| F095/Trig.lean | 15-dimensional trigonometric space | 255 |
| F095/Moment.lean | moment matrix, lift proposition in abstract form | 318 |
| F095/Certificate.lean | converse of the lift proposition | 475 |
| F095/Main.lean | counting, main theorem | 248 |

Deviations from the manuscript proof:
1. Slice lemma by a polynomial identity over R[t]; no extension from invertible X.
2. The Gram factor is the manuscript's after a fixed orthogonal column change.
3. The matching lemma is verified by algebraic certificates checked by `ring` (generated with a computer algebra system, then kernel-checked), not by the value-and-derivative argument.
4. Singular X is handled with (X + eps I)^(-1) and eps -> 0, not a pseudo-inverse.

Not covered: the companion result that the cone is not spectrahedral (that one is in openai/math).
