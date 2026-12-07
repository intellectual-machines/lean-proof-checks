import Influence.Defs

/-!
The two-to-four estimate, manuscript (2.4): with `ρ = σ/4`, `E[(T g)^4] ≤ (E[g^2])^2`.

Set-up: we work in coefficient space. For a family `c : Finset J → ℝ` put
`Tc c x = ∑ S, ρ^|S| * c S * χ_S x` and prove `E[(Tc c)^4] ≤ (∑ S, c S ^ 2)^2` by induction on a
finset of active coordinates containing the supports. Parseval is used once, at the very end.
-/
open Finset BigOperators

namespace Influence.Hyper
open Influence

/-- The one-coordinate inequality. -/
theorem one_coordinate (p σ a b : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 = p * (1 - p)) :
    p * (a + σ / 4 * b * ((1 - p) / σ)) ^ 4 + (1 - p) * (a + σ / 4 * b * (-p / σ)) ^ 4
      ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have e1 : σ / 4 * b * ((1 - p) / σ) = b * (1 - p) / 4 := by field_simp
  have e2 : σ / 4 * b * (-p / σ) = -(b * p) / 4 := by field_simp
  rw [e1, e2]
  have hq : 0 < 1 - p := by linarith
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  nlinarith [sq_nonneg (a * b), sq_nonneg (b ^ 2), sq_nonneg (a ^ 2), mul_pos hp0 hq, sq_nonneg (a * b * (1 - 2 * p)), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a * b - b ^ 2), sq_nonneg (a * b + b ^ 2), mul_nonneg (mul_pos hp0 hq).le (sq_nonneg (a * b)), mul_nonneg (mul_pos hp0 hq).le (sq_nonneg (b ^ 2)), mul_nonneg (mul_pos hp0 hq).le (sq_nonneg (a * b - b ^ 2 * (1 - 2 * p) / 8)), mul_nonneg (mul_pos hp0 hq).le (sq_nonneg (a * b + b ^ 2 * (1 - 2 * p) / 8))]

variable {J : Type} [Fintype J] [DecidableEq J]

/-! ### The product weight -/

lemma weight_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Cube J) : 0 ≤ weight p x := by
  unfold weight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma weight_sum (p : ℝ) : ∑ x : Cube J, weight p x = 1 := by
  unfold weight
  have h : ∑ x : J → Bool, ∏ i, (if x i then p else 1 - p)
      = ∏ _i : J, ∑ b : Bool, (if b then p else 1 - p) :=
    (Fintype.prod_sum (fun (_ : J) (b : Bool) => if b then p else 1 - p)).symm
  rw [h]
  have h1 : ∑ b : Bool, (if b then p else 1 - p) = 1 := by
    rw [Fintype.sum_bool]; norm_num
  simp [h1]

/-- The weight of the coordinates other than `i`. -/
noncomputable def W (p : ℝ) (i : J) (x : Cube J) : ℝ :=
  ∏ j ∈ (univ : Finset J).erase i, if x j then p else 1 - p

lemma weight_update (p : ℝ) (i : J) (x : Cube J) (b : Bool) :
    weight p (Function.update x i b) = (if b then p else 1 - p) * W p i x := by
  unfold weight W
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma expect_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Cube J → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ expect p f := by
  unfold expect
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (weight_nonneg p hp0 hp1 x) (h x))

lemma expect_mono (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : Cube J → ℝ) (h : ∀ x, f x ≤ g x) :
    expect p f ≤ expect p g := by
  unfold expect
  exact Finset.sum_le_sum
    (fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nonneg p hp0 hp1 x))

/-- Averaging over one coordinate first does not change the expectation. -/
lemma expect_split (p : ℝ) (i : J) (h : Cube J → ℝ) :
    expect p h = expect p (fun x =>
      p * h (Function.update x i true) + (1 - p) * h (Function.update x i false)) := by
  unfold expect
  let fl : Cube J → Cube J := fun x => Function.update x i (!x i)
  have hfl : Function.Involutive fl := by
    intro x
    show Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i)) i) = x
    simp
  have re : ∀ G : Cube J → ℝ, ∑ x, G (fl x) = ∑ x, G x := fun G =>
    Fintype.sum_bijective fl hfl.bijective _ _ (fun x => rfl)
  have key : ∀ x : Cube J, weight p x * h x + weight p (fl x) * h (fl x)
      = weight p x * (p * h (Function.update x i true) + (1 - p) * h (Function.update x i false))
        + weight p (fl x) * (p * h (Function.update (fl x) i true)
          + (1 - p) * h (Function.update (fl x) i false)) := by
    intro x
    have e1 : ∀ b, Function.update (fl x) i b = Function.update x i b := by
      intro b
      show Function.update (Function.update x i (!x i)) i b = _
      exact Function.update_idem _ _ _
    rw [e1, e1]
    have w1 : weight p (Function.update x i true) = p * W p i x := by
      simpa using weight_update p i x true
    have w0 : weight p (Function.update x i false) = (1 - p) * W p i x := by
      simpa using weight_update p i x false
    cases hb : x i
    · have hx : Function.update x i false = x := by
        rw [← hb]; exact Function.update_eq_self i x
      have hf : fl x = Function.update x i true := by
        show Function.update x i (!x i) = _
        rw [hb]; rfl
      rw [hf, w1]
      rw [hx] at w0
      rw [w0]
      have hh : h x = h (Function.update x i false) := by rw [hx]
      rw [hh]; ring
    · have hx : Function.update x i true = x := by
        rw [← hb]; exact Function.update_eq_self i x
      have hf : fl x = Function.update x i false := by
        show Function.update x i (!x i) = _
        rw [hb]; rfl
      rw [hf, w0]
      rw [hx] at w1
      rw [w1]
      have hh : h x = h (Function.update x i true) := by rw [hx]
      rw [hh]; ring
  have s1 := Finset.sum_congr (rfl : (univ : Finset (Cube J)) = univ) (fun x _ => key x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at s1
  have r1 : ∑ x, weight p (fl x) * h (fl x) = ∑ x, weight p x * h x :=
    re (fun x => weight p x * h x)
  have r2 : ∑ x, weight p (fl x) * (p * h (Function.update (fl x) i true)
          + (1 - p) * h (Function.update (fl x) i false))
      = ∑ x, weight p x * (p * h (Function.update x i true)
          + (1 - p) * h (Function.update x i false)) :=
    re (fun x => weight p x * (p * h (Function.update x i true)
          + (1 - p) * h (Function.update x i false)))
  linarith

/-- Cauchy–Schwarz in the form needed. -/
lemma cs (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U V : Cube J → ℝ) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hU : expect p (fun x => U x ^ 4) ≤ α ^ 2) (hV : expect p (fun x => V x ^ 4) ≤ β ^ 2) :
    expect p (fun x => U x ^ 2 * V x ^ 2) ≤ α * β := by
  have hw := fun x : Cube J => weight_nonneg p hp0 hp1 x
  have h : (∑ x, (Real.sqrt (weight p x) * U x ^ 2) * (Real.sqrt (weight p x) * V x ^ 2)) ^ 2
      ≤ (∑ x, (Real.sqrt (weight p x) * U x ^ 2) ^ 2)
        * ∑ x, (Real.sqrt (weight p x) * V x ^ 2) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e1 : ∑ x, (Real.sqrt (weight p x) * U x ^ 2) * (Real.sqrt (weight p x) * V x ^ 2)
      = expect p (fun x => U x ^ 2 * V x ^ 2) := by
    unfold expect
    apply Finset.sum_congr rfl
    intro x _
    have hs := Real.mul_self_sqrt (hw x)
    calc Real.sqrt (weight p x) * U x ^ 2 * (Real.sqrt (weight p x) * V x ^ 2)
        = (Real.sqrt (weight p x) * Real.sqrt (weight p x)) * (U x ^ 2 * V x ^ 2) := by ring
      _ = weight p x * (U x ^ 2 * V x ^ 2) := by rw [hs]
  have e2 : ∀ U : Cube J → ℝ, ∑ x, (Real.sqrt (weight p x) * U x ^ 2) ^ 2
      = expect p (fun x => U x ^ 4) := by
    intro U
    unfold expect
    apply Finset.sum_congr rfl
    intro x _
    have hs := Real.mul_self_sqrt (hw x)
    calc (Real.sqrt (weight p x) * U x ^ 2) ^ 2
        = (Real.sqrt (weight p x) * Real.sqrt (weight p x)) * U x ^ 4 := by ring
      _ = weight p x * U x ^ 4 := by rw [hs]
  rw [e1, e2, e2] at h
  have hV0 : 0 ≤ expect p (fun x => V x ^ 4) :=
    expect_nonneg p hp0 hp1 _ (fun x => by positivity)
  have hU0 : 0 ≤ expect p (fun x => U x ^ 4) :=
    expect_nonneg p hp0 hp1 _ (fun x => by positivity)
  have h' : expect p (fun x => U x ^ 2 * V x ^ 2) ^ 2 ≤ (α * β) ^ 2 := by
    calc expect p (fun x => U x ^ 2 * V x ^ 2) ^ 2
        ≤ expect p (fun x => U x ^ 4) * expect p (fun x => V x ^ 4) := h
      _ ≤ α ^ 2 * β ^ 2 := mul_le_mul hU hV hV0 (sq_nonneg α)
      _ = (α * β) ^ 2 := by ring
  have hab : 0 ≤ α * β := mul_nonneg hα hβ
  by_contra hn
  push_neg at hn
  nlinarith

/-- The inductive step, for abstract functions. -/
lemma step (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : J) (F u v : Cube J → ℝ) (α β : ℝ)
    (hu : ∀ x b, u (Function.update x i b) = u x)
    (hv : ∀ x b, v (Function.update x i b) = v x)
    (hdec : ∀ x, F x = u x + sig p / 4 * v x * (((if x i then (1 : ℝ) else 0) - p) / sig p))
    (hA : expect p (fun x => u x ^ 4) ≤ α ^ 2) (hB : expect p (fun x => v x ^ 4) ≤ β ^ 2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    expect p (fun x => F x ^ 4) ≤ (α + β) ^ 2 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hσ : 0 < sig p := Real.sqrt_pos.2 hpos
  have hσ2 : sig p ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  have h1 : expect p (fun x => F x ^ 4) ≤ expect p (fun x => (u x ^ 2 + v x ^ 2) ^ 2) := by
    rw [expect_split p i (fun x => F x ^ 4)]
    refine expect_mono p hp0.le hp1.le _ _ (fun x => ?_)
    show p * F (Function.update x i true) ^ 4 + (1 - p) * F (Function.update x i false) ^ 4
      ≤ (u x ^ 2 + v x ^ 2) ^ 2
    rw [hdec (Function.update x i true), hdec (Function.update x i false),
      hu x true, hu x false, hv x true, hv x false]
    have e1 : ((if (Function.update x i true) i then (1 : ℝ) else 0) - p) = 1 - p := by simp
    have e0 : ((if (Function.update x i false) i then (1 : ℝ) else 0) - p) = -p := by simp
    rw [e1, e0]
    exact one_coordinate p (sig p) (u x) (v x) hp0 hp1 hσ hσ2
  have h2 : expect p (fun x => (u x ^ 2 + v x ^ 2) ^ 2)
      = expect p (fun x => u x ^ 4) + 2 * expect p (fun x => u x ^ 2 * v x ^ 2)
        + expect p (fun x => v x ^ 4) := by
    unfold expect
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h3 := cs p hp0.le hp1.le u v α β hα hβ hA hB
  nlinarith

/-! ### Coefficient space -/

/-- The noise operator in coefficient space. -/
noncomputable def Tc (p ρ : ℝ) (c : Finset J → ℝ) (x : Cube J) : ℝ :=
  ∑ S, ρ ^ S.card * c S * chi p S x

lemma sum_split (i : J) (f : Finset J → ℝ) :
    ∑ S, f S = ∑ S ∈ ((univ : Finset J).erase i).powerset, (f S + f (insert i S)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase i univ),
    Finset.insert_erase (mem_univ i), Finset.powerset_univ]

lemma notMem_of_mem_pow {i : J} {S : Finset J}
    (hS : S ∈ ((univ : Finset J).erase i).powerset) : i ∉ S :=
  fun h => Finset.notMem_erase i univ (Finset.mem_powerset.1 hS h)

lemma chi_insert (p : ℝ) (i : J) (S : Finset J) (hi : i ∉ S) (x : Cube J) :
    chi p (insert i S) x = ((if x i then (1 : ℝ) else 0) - p) / sig p * chi p S x := by
  unfold chi
  rw [Finset.prod_insert hi]

lemma chi_update (p : ℝ) (i : J) (S : Finset J) (hi : i ∉ S) (x : Cube J) (b : Bool) :
    chi p S (Function.update x i b) = chi p S x := by
  unfold chi
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Function.update_of_ne hji]

lemma Tc_const (p ρ : ℝ) (i : J) (c : Finset J → ℝ) (hc : ∀ S, i ∈ S → c S = 0)
    (x : Cube J) (b : Bool) : Tc p ρ c (Function.update x i b) = Tc p ρ c x := by
  unfold Tc
  apply Finset.sum_congr rfl
  intro S _
  by_cases hi : i ∈ S
  · rw [hc S hi]; ring
  · rw [chi_update p i S hi]

lemma Tc_decomp (p ρ : ℝ) (i : J) (c : Finset J → ℝ) (x : Cube J) :
    Tc p ρ c x = Tc p ρ (fun S => if i ∈ S then 0 else c S) x
      + ρ * (((if x i then (1 : ℝ) else 0) - p) / sig p)
        * Tc p ρ (fun S => if i ∈ S then 0 else c (insert i S)) x := by
  unfold Tc
  rw [sum_split i, sum_split i, sum_split i, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hi : i ∉ S := notMem_of_mem_pow hS
  have hi' : i ∈ insert i S := Finset.mem_insert_self i S
  rw [chi_insert p i S hi, Finset.card_insert_of_notMem hi]
  simp only [if_neg hi, if_pos hi']
  ring

lemma sq_split (i : J) (c : Finset J → ℝ) :
    ∑ S, c S ^ 2 = ∑ S, (if i ∈ S then (0 : ℝ) else c S) ^ 2
      + ∑ S, (if i ∈ S then (0 : ℝ) else c (insert i S)) ^ 2 := by
  rw [sum_split i, sum_split i, sum_split i, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hi : i ∉ S := notMem_of_mem_pow hS
  have hi' : i ∈ insert i S := Finset.mem_insert_self i S
  simp only [if_neg hi, if_pos hi']
  ring

/-- Tensorisation: the two-to-four estimate in coefficient space. -/
theorem tensor (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (A : Finset J) :
    ∀ c : Finset J → ℝ, (∀ S, ¬ S ⊆ A → c S = 0) →
      expect p (fun x => Tc p (sig p / 4) c x ^ 4) ≤ (∑ S, c S ^ 2) ^ 2 := by
  induction A using Finset.induction_on with
  | empty =>
    intro c hc
    have hz : ∀ S : Finset J, S ≠ ∅ → c S = 0 :=
      fun S hS => hc S (fun h => hS (Finset.subset_empty.1 h))
    have hT : ∀ x, Tc p (sig p / 4) c x = c ∅ := by
      intro x
      unfold Tc
      rw [Finset.sum_eq_single ∅]
      · simp [chi]
      · intro S _ hS
        rw [hz S hS]; ring
      · intro h; exact absurd (mem_univ _) h
    have hs : ∑ S, c S ^ 2 = c ∅ ^ 2 := by
      rw [Finset.sum_eq_single ∅]
      · intro S _ hS
        rw [hz S hS]; ring
      · intro h; exact absurd (mem_univ _) h
    simp only [hT, hs]
    unfold expect
    rw [← Finset.sum_mul, weight_sum]
    apply le_of_eq
    ring
  | insert i A hi ih =>
    intro c hc
    have hA := ih (fun S => if i ∈ S then 0 else c S) (by
      intro S hS
      show (if i ∈ S then (0 : ℝ) else c S) = 0
      by_cases h : i ∈ S
      · rw [if_pos h]
      · rw [if_neg h]
        apply hc
        intro hsub
        apply hS
        intro j hj
        rcases Finset.mem_insert.1 (hsub hj) with h' | h'
        · exact absurd (h' ▸ hj) h
        · exact h')
    have hB := ih (fun S => if i ∈ S then 0 else c (insert i S)) (by
      intro S hS
      show (if i ∈ S then (0 : ℝ) else c (insert i S)) = 0
      by_cases h : i ∈ S
      · rw [if_pos h]
      · rw [if_neg h]
        apply hc
        intro hsub
        apply hS
        intro j hj
        rcases Finset.mem_insert.1 (hsub (Finset.mem_insert_of_mem hj)) with h' | h'
        · exact absurd (h' ▸ hj) h
        · exact h')
    rw [sq_split i c]
    exact step p hp0 hp1 i (Tc p (sig p / 4) c)
      (Tc p (sig p / 4) (fun S => if i ∈ S then 0 else c S))
      (Tc p (sig p / 4) (fun S => if i ∈ S then 0 else c (insert i S))) _ _
      (fun x b => Tc_const p _ i _ (fun S h => if_pos h) x b)
      (fun x b => Tc_const p _ i _ (fun S h => if_pos h) x b)
      (fun x => by rw [Tc_decomp p _ i c x]; ring)
      hA hB
      (Finset.sum_nonneg (fun S _ => sq_nonneg _))
      (Finset.sum_nonneg (fun S _ => sq_nonneg _))

/-- Manuscript (2.4): the two-to-four estimate with `ρ = σ/4`. -/
theorem hyper (hP : Influence.StmtParseval) : Influence.StmtHyper := by
  intro J _ _ p hp0 hp1 g
  have h := tensor p hp0 hp1 (univ : Finset J) (coef p g)
    (fun S hS => absurd (Finset.subset_univ S) hS)
  rw [hP J p hp0 hp1 g] at h
  exact h

end Influence.Hyper

#print axioms Influence.Hyper.hyper
