/-
Family 084: main theorem (Theorem 1.1 of "The geometric case of the Erdős similarity
conjecture", openai/math), assembled from
* `main_of_periodic`      (Section 2)                    -- `F084.Reduction`
* `average_imp_periodic`  (end of Section 5)             -- `F084.Final`
* `average`               (Sections 3, 4, Lemma 5.1)     -- `F084.Random`
-/
import F084.Reduction
import F084.Final
import F084.Random

namespace F084

/-- Proposition 2.1 of the paper. -/
theorem periodicHitting (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : PeriodicHitting q :=
  average_imp_periodic q hq0 hq1 (fun p hp0 hp1 => average q p hq0 hq1 hp0 hp1)

/-- Theorem 1.1 of the paper. -/
theorem main_theorem : MainTheorem := main_of_periodic periodicHitting

end F084

#print axioms F084.main_theorem
