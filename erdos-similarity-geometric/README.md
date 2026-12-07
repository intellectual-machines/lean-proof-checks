# Independent Lean check: "The geometric case of the Erdős similarity conjecture" (openai/math, family 084)

Status: main theorem (manuscript Theorem 1.1) fully proved.
`#print axioms F084.main_theorem` -> [propext, Classical.choice, Quot.sound]. No `sorry`. Comparator passes.

Statement (`F084Challenge.lean`): for every q in (0,1) and eta in (0,1) there is a compact E in [0,1]
with Lebesgue measure > 1 - eta such that for every real x and every nonzero real s, some point
x + s q^n with n >= 1 lies outside E.

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7 (the pins openai/math uses).
Build: `lake exe cache get && lake build`.

| File | Manuscript item | Lines |
|---|---|---|
| F084/Defs.lean | Theorem 1.1 and Proposition 2.1, statements | 31 |
| F084/Reduction.lean | Section 2: Proposition 2.1 implies Theorem 1.1 | 302 |
| F084/Interface.lean | what the random construction must deliver (`Average`) | 44 |
| F084/Grid.lean | Section 3: grid keys, nesting, stability density, separation | 558 |
| F084/RandomProb.lean | finite product probability, generic lemmas | 144 |
| F084/Tree.lean | windows, routing, stable centres, representative scales | 497 |
| F084/RandomTree.lean | Lemmas 4.1 to 4.3 and 5.1: density, independent tests, miss bound | 501 |
| F084/Random.lean | parameter choice; the construction satisfies `Average` | 223 |
| F084/Final.lean | end of Section 5: enlargement, averaging, exceptional set, 6p budget | 390 |
| F084/Main.lean | Proposition 2.1 and Theorem 1.1 | 24 |

Deviations from the manuscript proof (the mechanism is the manuscript's):
1. The tree construction is a recursion on height. Probabilities are finite weighted sums; there are
   no sigma-fields or atoms.
2. Window lengths are r_h = r_0 + (span of a child subtree with one gap) instead of a maximum.
3. Stability is required at every window including the first.
4. Representative scales come from a monotone integer-valued function of t, without midpoints.
5. Parameters are chosen without logarithms: (1 - p/2)^m < q^2 fixes the branching.
6. Open enlargements use outer regularity of Lebesgue measure rather than explicit fattening.
7. Section 2 uses budgets eta/480 * 4^(-n) over four families of scales; the manuscript uses one
   family indexed by the integers.

Not covered: the claim that this case was open, and the manuscript's remarks on history.
`check.py` is a numeric model of the manuscript's construction used during the hand audit.
