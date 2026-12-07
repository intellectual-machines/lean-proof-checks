/-
Family 084: statement interface for Proposition 2.1 (Sections 3-5 of the paper).

`Average q p` packages what the random construction of Sections 3-4 and
Lemma 5.1 deliver, as a finite weighted family of periodic cell sets.
Nothing here is assumed: every `Prop` below is to be proved in its own file.

* `F084.Final`   proves `average_imp_periodic : (∀ p, 0 < p → p < 1 → Average q p) → PeriodicHitting q`
                 (the deterministic end of Section 5: open enlargement, closed exceptional set,
                 averaging, outer regularity).
* `F084.Random`  proves `average : 0 < q → q < 1 → 0 < p → p < 1 → Average q p`
                 (Sections 3, 4 and Lemma 5.1 with the parameter choice).
-/
import F084.Defs

namespace F084

open MeasureTheory Set
open scoped Classical

/-- Periodic grid key at resolution `N`: `⌊N · {z}⌋`. -/
noncomputable def key (N : ℕ) (z : ℝ) : ℕ := ⌊(N : ℝ) * Int.fract z⌋₊

/-- The `1`-periodic union of half-open grid cells selected by a table `b`. -/
def cellSet (N : ℕ) (b : ℕ → Bool) : Set ℝ := {z | b (key N z) = true}

/-- Output of the random construction for ratio `q` and budget `p`:
a finite probability space `(Ω, w)` of tables at one resolution `N`, a finite index set `Idx`,
and a measurable periodic set `S` of stable centres, with
(1) `ρ(ℝ ∖ S) ≤ p`, (2) expected density of the cell set `≤ p`,
(3) for every stable centre, the probability that some scale `t ∈ [1,2]` misses the cell set
at every index of `Idx` is `≤ 2p`. -/
def Average (q p : ℝ) : Prop :=
  ∃ (N : ℕ) (Idx : Finset ℕ) (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (b : Ω → ℕ → Bool)
    (S : Set ℝ),
    0 < N ∧ (∀ n ∈ Idx, 1 ≤ n) ∧ (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
    MeasurableSet S ∧ (∀ x : ℝ, x + 1 ∈ S ↔ x ∈ S) ∧
    volume (Sᶜ ∩ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal p ∧
    (∑ ω, w ω * (((Finset.range N).filter (fun k => b ω k = true)).card / (N : ℝ)) ≤ p) ∧
    ∀ x ∈ S, ∑ ω, w ω *
      (if ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ Idx, x + t * q ^ n ∉ cellSet N (b ω) then (1 : ℝ) else 0)
        ≤ 2 * p

end F084
