import Mathlib

/-!
Comparator challenge: statement of Theorem 1.1 of "A uniform influence bound for hypergraph
properties" (openai/math family 186), with the proof left open. Definitions are copied verbatim
from `Influence/Defs.lean`.
-/
open Finset BigOperators

namespace Influence

abbrev Cube (J : Type) : Type := J → Bool

section General
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def weight (p : ℝ) (x : Cube J) : ℝ := ∏ i, if x i then p else 1 - p

noncomputable def expect (p : ℝ) (g : Cube J → ℝ) : ℝ := ∑ x, weight p x * g x

def val (f : Cube J → Bool) (x : Cube J) : ℝ := if f x then 1 else 0

noncomputable def variance (p : ℝ) (f : Cube J → Bool) : ℝ :=
  expect p (fun x => val f x ^ 2) - expect p (val f) ^ 2

noncomputable def influence (p : ℝ) (f : Cube J → Bool) (i : J) : ℝ :=
  expect p (fun x => if f (Function.update x i true) ≠ f (Function.update x i false) then 1 else 0)

noncomputable def totalInfluence (p : ℝ) (f : Cube J → Bool) : ℝ := ∑ i, influence p f i

end General

abbrev Edge (n r : ℕ) : Type := {e : Finset (Fin n) // e.card = r}

def mapEdge {n r : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n r) : Edge n r :=
  ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩

def IsProperty {n r : ℕ} (f : Cube (Edge n r) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n r)), f (fun e => x (mapEdge σ e)) = f x

def MainTheorem : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, ∀ n : ℕ, r ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ f : Cube (Edge n r) → Bool, IsProperty f →
      variance p f ≤ C / Real.log n ^ ((r : ℝ) / (r - 1)) * totalInfluence p f

theorem main_theorem : MainTheorem := by
  sorry

end Influence
