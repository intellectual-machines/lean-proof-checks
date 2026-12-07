import Mathlib

/-!
Comparator challenge: Theorem 1.1 of "The geometric case of the Erdős similarity conjecture"
(openai/math family 084), with the proof left open.
-/
namespace F084

open MeasureTheory Set

def MainTheorem : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ η : ℝ, 0 < η → η < 1 →
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (1 - η) < volume E ∧
      ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x + s * q ^ n ∉ E

theorem main_theorem : MainTheorem := by
  sorry

end F084
