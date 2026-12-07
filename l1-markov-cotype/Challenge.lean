import Mathlib

/-!
Comparator challenge: statement of Theorem 1.2 of "Metric Markov cotype two of ℓ₁"
(openai/math family 332), with the proof left open.
-/
open Finset BigOperators

namespace Pilot

/-- Real `ℓ₁`. -/
abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1

/-- Mendel–Naor metric Markov cotype two with constant `C` (manuscript Definition 1.1). -/
def HasMetricMarkovCotypeTwo (X : Type*) [PseudoMetricSpace X] (C : ℝ) : Prop :=
  ∀ (n t : ℕ), 0 < t → ∀ (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, 0 ≤ π i) → ∑ i, π i = 1 → (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) →
    (∀ i j, π i * A i j = π j * A j i) →
    ∀ x : Fin n → X, ∃ y : Fin n → X,
      ∑ i, π i * dist (x i) (y i) ^ 2 + t * ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2
        ≤ C ^ 2 * ∑ i, ∑ j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j
            * dist (x i) (x j) ^ 2

theorem l1_metric_markov_cotype_two : HasMetricMarkovCotypeTwo L1 (12 * Real.sqrt 21) := by
  sorry

end Pilot
