/-
Family 084: "The geometric case of the Erdős similarity conjecture" (OpenAI, 5 Oct 2026).
Statement of the main theorem (Theorem 1.1) and of the intermediate
Proposition 2.1.  No proofs in this file.
-/
import Mathlib

namespace F084

open MeasureTheory Set

/-- **Theorem 1.1 of the paper.**  For every `q ∈ (0,1)` and `η ∈ (0,1)` there is a compact
set `E ⊆ [0,1]` with Lebesgue measure `> 1 - η` such that for every centre `x` and every
nonzero dilation `s`, some point `x + s q^n` (`n ≥ 1`) of the affine copy of
`G_q = {q^n : n ≥ 1}` lies outside `E`. -/
def MainTheorem : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 → ∀ η : ℝ, 0 < η → η < 1 →
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (1 - η) < volume E ∧
      ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x + s * q ^ n ∉ E

/-- **Proposition 2.1 of the paper** (for a fixed ratio `q`).  For every `p ∈ (0,1)` there is
an open `1`-periodic set `H` of density `ρ(H) = m(H ∩ [0,1)) ≤ 6p` that meets `x + t G_q`
for every centre `x` and every normalised scale `t ∈ [1,2]`. -/
def PeriodicHitting (q : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    ∃ H : Set ℝ, IsOpen H ∧ (∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) ∧
      volume (H ∩ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (6 * p) ∧
      ∀ x t : ℝ, 1 ≤ t → t ≤ 2 → ∃ n : ℕ, 1 ≤ n ∧ x + t * q ^ n ∈ H

end F084
