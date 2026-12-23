# Independent Lean check: "Linear Variance of the Random 3-SAT Hitting Time" (openai/math, family 235), upper bound

Status: the linear upper bound is fully proved in two forms.
`#print axioms` for both -> [propext, Classical.choice, Quot.sound]. No `sorry`. Comparator passes on both.

Statements (`F235Challenge.lean`):
- `F235.main_theorem`: there is C such that for every n >= 3, with 10n independent uniform proper 3-clauses
  on n variables and T = first unsatisfiable prefix length capped at 10n, Var(T) <= C n. Finite and measure-free.
- `F235.uncapped`: the same bound for the uncapped hitting time H under the infinite product measure, in the
  model of openai/math `lean/ComparatorChallenges/SATVariance.lean` (definitions copied verbatim).
  As in that file, the variance is Mathlib's `ProbabilityTheory.variance`.

Toolchain: Lean 4 v4.34.1, Mathlib d13f23b7. Build: `lake exe cache get && lake build`.

| File | Manuscript item | Lines |
|---|---|---|
| F235/Defs.lean | definitions | 48 |
| F235/Avg.lean | finite averages, Efron-Stein | 354 |
| F235/Clauses.lean | clauses as literal sets, counts | 202 |
| F235/Potential.lean | Lemmas 2.1, 2.2 | 382 |
| F235/Resample.lean | exposure as a resampling involution | 242 |
| F235/Model1.lean | root-test bound (Lemma 3.2) | 396 |
| F235/Model2.lean | occupation estimate, Proposition 4.3 | 476 |
| F235/Moments.lean | Lemma 4.4 | 453 |
| F235/Upstream.lean | cap removal: 81 declarations copied from openai/math `OAI/Probability/SATVariance` (Apache 2.0) | 684 |
| F235/Main.lean | assembly, both theorems | 409 |

Deviations from the manuscript proof: conditioning on the exposure is replaced by a measure-preserving swap with
fresh clauses; the duration bound is pathwise, so one filtration is not needed; constants are crude.

Not covered: the matching lower bound Var(H_n) >= c n, which the manuscript takes from Wilson (2002).
The capped theorem is independent of OpenAI's Lean code. The uncapped theorem reuses their cap-removal lemmas.
