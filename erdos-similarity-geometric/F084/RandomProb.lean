/-
Family 084, Sections 3-5: generic finite-probability lemmas used by `F084.Random`.
Independent biased bits on a finite coordinate type, product weights on function types,
and the "first selected child" combinator.  No measure theory.
-/
import Mathlib

namespace F084

open Finset

noncomputable section

/-! ### First `true` index -/

/-- Index of the first `true` entry of `f`, or `Fin.last m` (the default child) if there is none. -/
def firstTrue {m : ℕ} (f : Fin m → Bool) : Fin (m + 1) :=
  if h : ∃ j : Fin m, f j = true then (Fin.find (fun j => f j = true) h).castSucc else Fin.last m

theorem firstTrue_eq_last {m : ℕ} {f : Fin m → Bool} :
    firstTrue f = Fin.last m ↔ ∀ j, f j = false := by
  unfold firstTrue
  split_ifs with h
  · constructor
    · intro h'; exact absurd h' (Fin.castSucc_lt_last _).ne
    · intro h'; obtain ⟨j, hj⟩ := h; rw [h' j] at hj; cases hj
  · simp only [true_iff]
    intro j
    by_contra hj
    exact h ⟨j, by simpa using hj⟩

theorem firstTrue_eq_castSucc {m : ℕ} {f : Fin m → Bool} {j : Fin m} :
    firstTrue f = j.castSucc ↔ f j = true ∧ ∀ j' < j, f j' = false := by
  unfold firstTrue
  split_ifs with h
  · rw [Fin.castSucc_inj, Fin.find_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun j' hj' => by simpa using h2 j' hj'⟩
  · constructor
    · intro h'; exact absurd h'.symm (Fin.castSucc_lt_last _).ne
    · intro h'; exact absurd ⟨j, h'.1⟩ h

/-! ### Independent biased bits -/

/-- Weight of one biased bit. -/
def bern (π : ℝ) : Bool → ℝ
  | true => π
  | false => 1 - π

@[simp] theorem bern_true (π : ℝ) : bern π true = π := rfl
@[simp] theorem bern_false (π : ℝ) : bern π false = 1 - π := rfl

theorem bern_nonneg {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (b : Bool) : 0 ≤ bern π b := by
  cases b
  · simpa using h1
  · simpa using h0

/-- Product weight of a table of independent `π`-biased bits. -/
def wT (π : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] (T : κ → Bool) : ℝ := ∏ k, bern π (T k)

theorem wT_nonneg {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) {κ : Type} [Fintype κ] [DecidableEq κ] (T : κ → Bool) :
    0 ≤ wT π T :=
  Finset.prod_nonneg (fun _ _ => bern_nonneg h0 h1 _)

theorem table_sum {κ : Type} [Fintype κ] [DecidableEq κ] (φ : κ → Bool → ℝ) :
    ∑ T : κ → Bool, ∏ k, φ k (T k) = ∏ k, (φ k true + φ k false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl (fun k _ => by simp)

theorem sum_wT (π : ℝ) {κ : Type} [Fintype κ] [DecidableEq κ] : ∑ T : κ → Bool, wT π T = 1 := by
  unfold wT
  rw [table_sum (fun _ b => bern π b)]
  simp

/-- Expectation of a product of functions of distinct entries of a table of independent bits. -/
theorem table_prod {κ ι : Type} [Fintype κ] [DecidableEq κ] (π : ℝ) (I : Finset ι)
    (a : ι → κ) (ha : Set.InjOn a (I : Set ι)) (f : ι → Bool → ℝ) :
    ∑ T : κ → Bool, wT π T * ∏ i ∈ I, f i (T (a i))
      = ∏ i ∈ I, (π * f i true + (1 - π) * f i false) := by
  have h1 : ∀ T : κ → Bool, wT π T * ∏ i ∈ I, f i (T (a i))
      = ∏ k, (bern π (T k) * ∏ i ∈ I with a i = k, f i (T k)) := by
    intro T
    rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise I a (fun i => f i (T (a i)))]
    unfold wT
    congr 1
    refine Finset.prod_congr rfl (fun k _ => Finset.prod_congr rfl (fun i hi => ?_))
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [h1]
  rw [table_sum (fun k b => bern π b * ∏ i ∈ I with a i = k, f i b),
    ← Finset.prod_fiberwise I a (fun i => π * f i true + (1 - π) * f i false)]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rcases (I.filter (fun i => a i = k)).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h]; simp
  · have hs : I.filter (fun i => a i = k) = {i} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi', hk'⟩
        exact ha hi' (Finset.mem_filter.mp hi).1 (hk'.trans (Finset.mem_filter.mp hi).2.symm)
      · rintro rfl; exact Finset.mem_filter.mp hi
    rw [hs]; simp

/-! ### Product weights on function types -/

theorem pi_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (φ : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, φ i (x i) = ∏ i, ∑ k, φ i k := by
  exact (Fintype.prod_sum φ).symm

theorem pi_prod {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (w : κ → ℝ) (F : ι → κ → ℝ) :
    ∑ x : ι → κ, (∏ i, w (x i)) * ∏ i, F i (x i) = ∏ i, ∑ k, w k * F i k := by
  rw [← pi_sum]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_mul_distrib.symm)

theorem pi_weight_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (w : κ → ℝ) (hw : ∑ k, w k = 1) :
    ∑ x : ι → κ, ∏ i, w (x i) = 1 := by
  rw [pi_sum]; simp [hw]

theorem pi_marginal {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (w : κ → ℝ) (hw : ∑ k, w k = 1)
    (i0 : ι) (F : κ → ℝ) :
    ∑ x : ι → κ, (∏ i, w (x i)) * F (x i0) = ∑ k, w k * F k := by
  have h1 : ∀ x : ι → κ, (∏ i, w (x i)) * F (x i0)
      = (∏ i, w (x i)) * ∏ i, (if i = i0 then F (x i) else 1) := by
    intro x; simp
  simp_rw [h1]
  rw [pi_prod w (fun i k => if i = i0 then F k else 1),
    Finset.prod_eq_single i0 (fun i _ hi => by simp [hi, hw]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

theorem pi_prod_castSucc {m : ℕ} {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∑ k, w k = 1)
    (F : Fin m → κ → ℝ) :
    ∑ x : Fin (m + 1) → κ, (∏ i, w (x i)) * ∏ j : Fin m, F j (x j.castSucc)
      = ∏ j : Fin m, ∑ k, w k * F j k := by
  have h1 : ∀ x : Fin (m + 1) → κ, (∏ i, w (x i)) * ∏ j : Fin m, F j (x j.castSucc)
      = (∏ i, w (x i)) *
        ∏ i, (Fin.lastCases (fun _ => (1 : ℝ)) (fun j => F j) i : κ → ℝ) (x i) := by
    intro x
    rw [Fin.prod_univ_castSucc (fun i => (Fin.lastCases (fun _ => (1 : ℝ)) (fun j => F j) i : κ → ℝ) (x i))]
    simp
  simp_rw [h1]
  rw [pi_prod, Fin.prod_univ_castSucc]
  simp [hw]

end

end F084
