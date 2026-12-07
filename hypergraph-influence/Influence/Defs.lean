import Mathlib

/-!
Shared definitions and the statement interface for the Lean proof of Theorem 1.1 of
"A uniform influence bound for hypergraph properties" (openai/math family 186).

Every `Stmt...` below is a `Prop`. Each worker proves one or more of them in its own file,
taking the statements it depends on as hypotheses. Nothing here is assumed.
-/
open Finset BigOperators

namespace Influence

/-- The discrete cube on a coordinate set `J`. -/
abbrev Cube (J : Type) : Type := J → Bool

section General
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Bernoulli(`p`) product weight. -/
noncomputable def weight (p : ℝ) (x : Cube J) : ℝ := ∏ i, if x i then p else 1 - p

/-- Expectation under the Bernoulli(`p`) product law. -/
noncomputable def expect (p : ℝ) (g : Cube J → ℝ) : ℝ := ∑ x, weight p x * g x

/-- `σ = √(p(1-p))`. -/
noncomputable def sig (p : ℝ) : ℝ := Real.sqrt (p * (1 - p))

/-- The `p`-biased character `χ_S`. -/
noncomputable def chi (p : ℝ) (S : Finset J) (x : Cube J) : ℝ :=
  ∏ i ∈ S, ((if x i then (1 : ℝ) else 0) - p) / sig p

/-- Fourier coefficient `ĝ(S) = E[g χ_S]`. -/
noncomputable def coef (p : ℝ) (g : Cube J → ℝ) (S : Finset J) : ℝ :=
  expect p (fun x => g x * chi p S x)

/-- A Boolean function as a 0/1 real. -/
def val (f : Cube J → Bool) (x : Cube J) : ℝ := if f x then 1 else 0

/-- Variance of a Boolean function. -/
noncomputable def variance (p : ℝ) (f : Cube J → Bool) : ℝ :=
  expect p (fun x => val f x ^ 2) - expect p (val f) ^ 2

/-- Pivotal influence of coordinate `i` (no extra factor `p(1-p)`; the event does not depend on
the `i`-th coordinate, so the full product law gives the manuscript's probability). -/
noncomputable def influence (p : ℝ) (f : Cube J → Bool) (i : J) : ℝ :=
  expect p (fun x => if f (Function.update x i true) ≠ f (Function.update x i false) then 1 else 0)

/-- Total influence. -/
noncomputable def totalInfluence (p : ℝ) (f : Cube J → Bool) : ℝ := ∑ i, influence p f i

/-- The operator `T χ_S = ρ^{|S|} χ_S`. -/
noncomputable def noise (p ρ : ℝ) (g : Cube J → ℝ) (x : Cube J) : ℝ :=
  ∑ S, ρ ^ S.card * coef p g S * chi p S x

/-- Combine an assignment `z` on the free coordinates `F` with an outside assignment `y`. -/
def merge (F : Finset J) (z : Cube F) (y : Cube J) : Cube J :=
  fun j => if h : j ∈ F then z ⟨j, h⟩ else y j

/-- The restricted function `f_y` on the free coordinates. -/
def restrict (F : Finset J) (f : Cube J → Bool) (y : Cube J) : Cube F → Bool :=
  fun z => f (merge F z y)

end General

/-- The `r`-element edges on the vertex set `Fin n`. -/
abbrev Edge (n r : ℕ) : Type := {e : Finset (Fin n) // e.card = r}

/-- Image of an edge under a vertex permutation. -/
def mapEdge {n r : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n r) : Edge n r :=
  ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩

/-- A hypergraph property: invariant under every permutation of the vertices. -/
def IsProperty {n r : ℕ} (f : Cube (Edge n r) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Cube (Edge n r)), f (fun e => x (mapEdge σ e)) = f x

/-- Edges meeting the vertex block `B` (the free coordinates `F_B`). -/
def freeEdges {n r : ℕ} (B : Finset (Fin n)) : Finset (Edge n r) :=
  Finset.univ.filter (fun e => ¬ Disjoint e.1 B)

/-- All `m`-element vertex blocks. -/
def blocks (n m : ℕ) : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m

/-! ### Statement interface -/

/-- Parseval. -/
def StmtParseval : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ g : Cube J → ℝ,
    ∑ S, coef p g S ^ 2 = expect p (fun x => g x ^ 2)

/-- Variance is the nonconstant Fourier mass (second identity of manuscript (2.3)). -/
def StmtVar : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ f : Cube J → Bool,
    variance p f = ∑ S ∈ (Finset.univ : Finset (Finset J)).filter (fun S => S.Nonempty),
      coef p (val f) S ^ 2

/-- Weighted Parseval (first identity of manuscript (2.3)). -/
def StmtWeighted : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ f : Cube J → Bool,
    ∑ S, (S.card : ℝ) * coef p (val f) S ^ 2 = p * (1 - p) * totalInfluence p f

/-- Two-to-four estimate, manuscript (2.4), with `ρ = σ/4`. -/
def StmtHyper : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ g : Cube J → ℝ,
    expect p (fun x => noise p (sig p / 4) g x ^ 4) ≤ expect p (fun x => g x ^ 2) ^ 2

/-- Manuscript Lemma 2.1 (low-degree mass). -/
def StmtLow : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ m : ℝ, 2 ≤ m →
    ∀ f : Cube J → Bool, (∀ i, influence p f i ≤ totalInfluence p f / m) →
      ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
        coef p (val f) S ^ 2 ≤ m ^ (-(1 / 4) : ℝ) * totalInfluence p f

/-- Fixed-block part of manuscript Lemma 3.1: Lemma 2.1 applied to every restriction, averaged
over the outside assignment. -/
def StmtRestrict : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (p : ℝ), 0 < p → p < 1 → ∀ m : ℝ, 2 ≤ m →
    ∀ (f : Cube J → Bool) (F : Finset J),
      (∀ (y : Cube J) (i : F),
        influence p (restrict F f y) i ≤ totalInfluence p (restrict F f y) / m) →
      ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
          (fun S => 1 ≤ (S ∩ F).card ∧ ((S ∩ F).card : ℝ) ≤ sig p * Real.log m / 64),
        coef p (val f) S ^ 2 ≤ m ^ (-(1 / 4) : ℝ) * ∑ e ∈ F, influence p f e

/-- Symmetry part of manuscript Lemma 3.1: after fixing the edges outside a block of `m > r`
vertices, every free edge has influence at most a `1/m` share of the total. -/
def StmtSymm : Prop :=
  ∀ (n r m : ℕ), 1 ≤ r → r < m → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ f : Cube (Edge n r) → Bool, IsProperty f → ∀ B : Finset (Fin n), B.card = m →
      ∀ (y : Cube (Edge n r)) (i : (freeEdges B : Finset (Edge n r))),
        influence p (restrict (freeEdges B) f y) i
          ≤ totalInfluence p (restrict (freeEdges B) f y) / m

/-- `Pr_B(e ∈ F_B) ≤ rm/n` for a uniform `m`-block. -/
def StmtCount : Prop :=
  ∀ (n r m : ℕ), 1 ≤ m → m ≤ n → ∀ e : Edge n r,
    (((blocks n m).filter (fun B => e ∈ (freeEdges B : Finset (Edge n r)))).card : ℝ)
      ≤ (r : ℝ) * m / n * (blocks n m).card

/-- Manuscript Lemma 3.2 (capturing a support at one vertex), in counting form. -/
def StmtCapture : Prop :=
  ∀ (n r m : ℕ), 3 ≤ r → r ≤ n → 1 ≤ m → m ≤ n → ∀ k : ℝ, 0 < k →
    (r : ℝ) * (k / r) ^ ((r : ℝ) / (r - 1)) * ((m : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 / 2 →
    ∀ S : Finset (Edge n r), 1 ≤ S.card → (S.card : ℝ) ≤ (k / r) ^ ((r : ℝ) / (r - 1)) →
      (m : ℝ) / (2 * n) * (blocks n m).card
        ≤ (((blocks n m).filter (fun B =>
            1 ≤ (S ∩ freeEdges B).card ∧ ((S ∩ freeEdges B).card : ℝ) ≤ k)).card : ℝ)

/-- Manuscript (3.4): captured low-degree mass. -/
def StmtCaptured : Prop :=
  ∀ (n r m : ℕ), 3 ≤ r → r + 1 ≤ m → m ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ f : Cube (Edge n r) → Bool, IsProperty f →
      (r : ℝ) * (sig p * Real.log m / 64 / r) ^ ((r : ℝ) / (r - 1)) * ((m : ℝ) - 1) / ((n : ℝ) - 1)
        ≤ 1 / 2 →
      ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
          (fun S => 1 ≤ S.card ∧
            (S.card : ℝ) ≤ (sig p * Real.log m / 64 / r) ^ ((r : ℝ) / (r - 1))),
        coef p (val f) S ^ 2 ≤ 2 * r * (m : ℝ) ^ (-(1 / 4) : ℝ) * totalInfluence p f

/-- **Manuscript Theorem 1.1.** -/
def MainTheorem : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, ∀ n : ℕ, r ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ f : Cube (Edge n r) → Bool, IsProperty f →
      variance p f ≤ C / Real.log n ^ ((r : ℝ) / (r - 1)) * totalInfluence p f

end Influence
