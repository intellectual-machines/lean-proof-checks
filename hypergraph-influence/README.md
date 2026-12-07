# Independent Lean check: "A uniform influence bound for hypergraph properties" (openai/math, family 186)

Status: main theorem (manuscript Theorem 1.1) fully proved. `Influence.main_theorem : MainTheorem`.
`#print axioms` -> [propext, Classical.choice, Quot.sound]. No `sorry`.
Comparator (22 Nov 2026, `comparator.json`, challenge `InfluenceChallenge.lean`): "Lean default kernel accepts the solution".

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7. Build: `lake exe cache get && lake build`.

Theorem: for every r >= 3 there is C_r such that for all n >= r, all 0 < p < 1 and every
permutation-invariant Boolean function f on r-uniform hypergraphs on n vertices,
Var_p(f) <= C_r / (log n)^(r/(r-1)) * I_p(f).

| File | Manuscript item | Lines |
|---|---|---|
| Influence/Defs.lean | Definitions and the statement interface (10 intermediate statements) | 190 |
| Influence/Fourier.lean | Parseval, eq. (2.3) | 246 |
| Influence/Hyper.lean | Two-to-four estimate (2.4) | 346 |
| Influence/Low.lean | Lemma 2.1 | 533 |
| Influence/Restrict.lean | Lemma 3.1, fixed block | 223 |
| Influence/Symm.lean | Lemma 3.1, symmetry | 273 |
| Influence/Count.lean | Lemma 3.1 averaging, Lemma 3.2 | 289 |
| Influence/Captured.lean | eq. (3.4) | 136 |
| Influence/Final.lean | Proof of Theorem 1.1 | 248 |
| Influence/Main.lean | Composition | 26 |

How it was made: the statement interface was written first; eight workers then proved one piece
each in parallel, each taking the other pieces as hypotheses; `Main.lean` composes them.

Deviations from the manuscript proof:
1. Lemma 2.1: Hölder with exponent 4/3 replaced by two Cauchy-Schwarz steps.
2. Lemma 3.1 symmetry: orbit of size at least m built from single vertex swaps, not from C(m,j).
3. Threshold N_r obtained from log = o(power), not explicit.

Not covered: Corollary 4.1 (threshold width), and the claim that this settles the
Friedgut-Kalai conjecture as posed in the literature.
