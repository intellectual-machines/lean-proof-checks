# Independent Lean check: "Metric Markov cotype two of l1" (openai/math, family 332)

Status: main theorem (manuscript Theorem 1.2, N_2(l1) <= 12*sqrt(21)) fully proved.
`#print axioms Pilot.l1_metric_markov_cotype_two` -> [propext, Classical.choice, Quot.sound]. No `sorry`.

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7 (same pins as openai/math at commit 4eaee875, 29 Oct 2026).
Build: `lake exe cache get && lake build`.

| File | Manuscript item | Lines |
|---|---|---|
| Pilot/Flat.lean | Lemma 3.1 (cubic map, quartic potential) | 110 |
| Pilot/Core.lean | eq. (5.6)+(5.7), martingale replaced by resolvent kernel | 144 |
| Pilot/Geom.lean | Lemma 4.1, abstract sequence form | 162 |
| Pilot/Resolvent.lean | kernel N = sum q^s A^s, Lemma 4.1 for the chain | 235 |
| Pilot/Cuts.lean | Lemma 2.1 (cut representation in l1) | 245 |
| Pilot/Main.lean | Definition 1.1, Theorem 1.2 | 146 |

Statement checked against the manuscript: Definition 1.1 is transcribed as `HasMetricMarkovCotypeTwo`
(n, t >= 1, pi nonnegative with sum 1, A stochastic and reversible, Cesaro average of A^1..A^t).
l1 is `lp (fun _ : Nat => Real) 1`.

Deviations from the manuscript proof:
1. Section 5.1 uses a stopped martingale. Here the same estimate is proved by summing Lemma 3.1
   against the kernel N with N(1 - qA) = 1 (no probability theory).
2. Lemma 2.1 uses the closed form b_B = (min_B x - max_{B^c} x)_+. Here the cut weights are built
   by induction on the point set (peel off a minimum); cuts with zero weight are kept.
3. Reversibility is used only through stationarity, as the manuscript's Remark 5.1 says.

Not covered: Corollary 6.1 (complex scalars), Corollary 6.2 (Lipschitz extension, which rests on
Mendel-Naor Corollary 1.13), the median formula (5.9), and the claim that the question was open.

Comparator (leanprover/comparator), run 22 Nov 2026 with `Challenge.lean` as the challenge module
and `comparator.json` as the config: "Lean default kernel accepts the solution".
