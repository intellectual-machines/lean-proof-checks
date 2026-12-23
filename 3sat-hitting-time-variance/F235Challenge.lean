import Mathlib

/-!
# Linear variance of the capped random 3-SAT hitting time (statement)

Finite, measure-free statement.  A proper 3-clause on `n` variables is a set of three
distinct variables together with a sign for each (the encoding of
`ComparatorChallenges/SATVariance.lean`, specialised to `k = 3`).  The sample space is
`Fin (10 * n) → Clause n` with the uniform probability, `T ω` is the first `m` such that
the first `m` clauses are unsatisfiable, capped at `L = 10 * n`.
-/

namespace F235

/-- A truth assignment of `n` Boolean variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A proper 3-clause: three distinct variables, each with a sign. -/
def Clause (n : ℕ) :=
  (s : {s : Finset (Fin n) // s.card = 3}) × (s.1 → Bool)

noncomputable instance clauseFintype (n : ℕ) : Fintype (Clause n) := by
  classical
  unfold Clause
  infer_instance

/-- The assignment `a` satisfies the clause `c`: some literal of `c` is true under `a`. -/
def Satisfies {n : ℕ} (c : Clause n) (a : Assignment n) : Prop :=
  ∃ v : c.1.1, a v = c.2 v

/-- The first `m` clauses of `ω` are simultaneously satisfiable. -/
def PrefixSAT {n L : ℕ} (ω : Fin L → Clause n) (m : ℕ) : Prop :=
  ∃ a : Assignment n, ∀ j : Fin L, j.1 < m → Satisfies (ω j) a

/-- The capped hitting time: the least `m` such that the first `m` clauses are
unsatisfiable, or `L` if this is smaller (or if there is no such `m`). -/
noncomputable def T {n L : ℕ} (ω : Fin L → Clause n) : ℝ :=
  ((sInf ({m : ℕ | ¬ PrefixSAT ω m} ∪ {L}) : ℕ) : ℝ)

/-- Mean of a real function on a finite type under the uniform probability. -/
noncomputable def mean {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)

/-- Variance under the uniform probability: mean of the square minus square of the mean. -/
noncomputable def variance {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  mean (fun ω => f ω ^ 2) - mean f ^ 2

/-- Linear upper bound for the variance of the capped random 3-SAT hitting time. -/
theorem main_theorem :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      variance (T : (Fin (10 * n) → Clause n) → ℝ) ≤ C * n := by
  sorry

end F235

/-!
## The uncapped hitting time for the infinite product measure

The model below is the one of `ComparatorChallenges/SATVariance.lean` (upstream namespace
`OAI.RandomKSAT`), copied verbatim.
-/

namespace F235

noncomputable section

open MeasureTheory ProbabilityTheory

namespace RandomKSAT

abbrev Assignment (n : ℕ) := Fin n → Bool

def Clause (n k : ℕ) :=
  (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)

instance clauseFintype (n k : ℕ) : Fintype (Clause n k) := by
  classical
  unfold Clause
  infer_instance

instance clauseMeasurableSpace (n k : ℕ) : MeasurableSpace (Clause n k) := ⊤

instance clauseMeasurableSingletonClass (n k : ℕ) :
    MeasurableSingletonClass (Clause n k) := ⟨fun _ => trivial⟩

def Satisfies {n k : ℕ} (c : Clause n k) (a : Assignment n) : Prop :=
  ∃ v : c.1.1, a v = c.2 v

abbrev Stream (n k : ℕ) := ℕ → Clause n k

def clauseLaw (n k : ℕ) : Measure (Clause n k) := uniformOn Set.univ

def streamLaw (n k : ℕ) : Measure (Stream n k) :=
  Measure.infinitePi (fun _ : ℕ => clauseLaw n k)

def PrefixSAT {n k : ℕ} (ω : Stream n k) (m : ℕ) : Prop :=
  ∃ a : Assignment n, ∀ i < m, Satisfies (ω i) a

def firstFailure {n k : ℕ} (ω : Stream n k) : ℕ∞ :=
  sInf ((fun m : ℕ => (m : ℕ∞)) '' {m | ¬ PrefixSAT ω m})

def H {n k : ℕ} (ω : Stream n k) : ℝ := (firstFailure ω).toNat

end RandomKSAT

end

/-- Linear upper bound for the variance of the uncapped random 3-SAT hitting time. -/
theorem uncapped :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
      ProbabilityTheory.variance (RandomKSAT.H : RandomKSAT.Stream n 3 → ℝ)
        (RandomKSAT.streamLaw n 3) ≤ C * n := by
  sorry

end F235
