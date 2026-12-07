import Influence.Defs

/-!
Fourier analysis on the `p`-biased cube: Parseval, the variance identity and the weighted
Parseval identity (manuscript (2.3)).
-/
open Finset BigOperators

namespace Influence.Fourier

variable {J : Type} [Fintype J] [DecidableEq J]

/-! ### One-coordinate facts -/

theorem sig_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sig p ^ 2 = p * (1 - p) :=
  Real.sq_sqrt (mul_nonneg hp0.le (by linarith))

theorem one_coord {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : Bool) :
    (if a then p else 1 - p) *
      (1 + ((if a then (1 : ℝ) else 0) - p) / sig p * (((if b then (1 : ℝ) else 0) - p) / sig p))
      = if a = b then 1 else 0 := by
  have hq : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (by linarith)
  have hs : sig p ^ 2 = p * (1 - p) := sig_sq hp0 hp1
  have e : ∀ s t : ℝ, 1 + s / sig p * (t / sig p) = (p * (1 - p) + s * t) / (p * (1 - p)) := by
    intro s t
    have : s / sig p * (t / sig p) = s * t / sig p ^ 2 := by ring
    rw [this, hs, add_div, div_self hq]
  rw [e, ← mul_div_assoc, div_eq_iff hq]
  cases a <;> cases b <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> ring

/-! ### The kernel identity -/

omit [DecidableEq J] in
theorem kernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Cube J) :
    weight p x * ∑ S, chi p S x * chi p S y = if x = y then 1 else 0 := by
  have h1 : ∑ S, chi p S x * chi p S y
      = ∏ i, (1 + ((if x i then (1 : ℝ) else 0) - p) / sig p *
          (((if y i then (1 : ℝ) else 0) - p) / sig p)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi
    rw [Finset.prod_mul_distrib]
  rw [h1]
  unfold weight
  rw [← Finset.prod_mul_distrib]
  have h2 : ∀ i ∈ (Finset.univ : Finset J),
      (if x i then p else 1 - p) * (1 + ((if x i then (1 : ℝ) else 0) - p) / sig p *
          (((if y i then (1 : ℝ) else 0) - p) / sig p)) = if x i = y i then 1 else 0 :=
    fun i _ => one_coord hp0 hp1 (x i) (y i)
  rw [Finset.prod_congr rfl h2]
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- Polarised Parseval. -/
theorem inner_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g h : Cube J → ℝ) :
    ∑ S, coef p g S * coef p h S = expect p (fun x => g x * h x) := by
  simp only [coef, expect, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have key : ∀ y, ∑ S, weight p x * (g x * chi p S x) * (weight p y * (h y * chi p S y))
      = g x * h y * weight p y * (if x = y then 1 else 0) := by
    intro y
    rw [← kernel hp0 hp1 x y, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [Finset.sum_congr rfl fun y _ => key y]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

theorem parseval : Influence.StmtParseval := by
  intro J _ _ p hp0 hp1 g
  simp only [sq]
  exact inner_eq hp0 hp1 g g

theorem var_eq : Influence.StmtVar := by
  intro J _ _ p hp0 hp1 f
  have hP := parseval J p hp0 hp1 (val f)
  have h0 : coef p (val f) ∅ = expect p (val f) := by
    simp [coef, chi]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset J))
    (fun S => S.Nonempty) (fun S => coef p (val f) S ^ 2)
  have hne : (Finset.univ : Finset (Finset J)).filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp [Finset.not_nonempty_iff_eq_empty]
  rw [hne, Finset.sum_singleton, h0] at hsplit
  unfold variance
  linarith

/-! ### Splitting off one coordinate -/

/-- The weight of the coordinates other than `i`. -/
noncomputable def cw (p : ℝ) (i : J) (x : Cube J) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset J).erase i, if x j then p else 1 - p

theorem weight_update (p : ℝ) (i : J) (x : Cube J) (b : Bool) :
    weight p (Function.update x i b) = (if b then p else 1 - p) * cw p i x := by
  unfold weight cw
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem sum_update (i : J) (F : Cube J → ℝ) :
    ∑ x, (F (Function.update x i true) + F (Function.update x i false)) = 2 * ∑ x, F x := by
  have hinv : Function.Involutive (fun x : Cube J => Function.update x i (!x i)) := by
    intro x
    simp
  have hflip : ∑ x : Cube J, F (Function.update x i (!x i)) = ∑ x, F x :=
    Fintype.sum_bijective _ hinv.bijective _ _ (fun _ => rfl)
  have hpt : ∀ x : Cube J, F (Function.update x i true) + F (Function.update x i false)
      = F x + F (Function.update x i (!x i)) := by
    intro x
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    cases h : x i with
    | false =>
      rw [h] at hx
      rw [hx, Bool.not_false, add_comm]
    | true =>
      rw [h] at hx
      rw [hx, Bool.not_true]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, hflip]
  ring

theorem expect_split (p : ℝ) (i : J) (G : Cube J → ℝ) :
    expect p G = (1 / 2) * ∑ x, cw p i x *
      (p * G (Function.update x i true) + (1 - p) * G (Function.update x i false)) := by
  unfold expect
  have h := sum_update i (fun x => weight p x * G x)
  have h2 : ∑ x, weight p x * G x = (1 / 2) * (2 * ∑ x, weight p x * G x) := by ring
  rw [h2, ← h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [weight_update, ↓reduceIte, Bool.false_eq_true]
  ring

omit [Fintype J] in
theorem chi_update_notMem (p : ℝ) {i : J} {S : Finset J} (h : i ∉ S) (x : Cube J) (b : Bool) :
    chi p S (Function.update x i b) = chi p S x := by
  unfold chi
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (by rintro rfl; exact h hj)]

omit [Fintype J] in
theorem chi_update_mem (p : ℝ) {i : J} {S : Finset J} (h : i ∈ S) (x : Cube J) (b : Bool) :
    chi p S (Function.update x i b)
      = ((if b then (1 : ℝ) else 0) - p) / sig p * chi p (S.erase i) x := by
  unfold chi
  rw [← Finset.mul_prod_erase S _ h]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Discrete derivative in direction `i`. -/
def D (i : J) (g : Cube J → ℝ) (x : Cube J) : ℝ :=
  g (Function.update x i true) - g (Function.update x i false)

omit [Fintype J] in
theorem D_update (i : J) (g : Cube J → ℝ) (x : Cube J) (b : Bool) :
    D i g (Function.update x i b) = D i g x := by
  simp [D, Function.update_idem]

/-- The part of `g` supported on the characters containing `i`. -/
noncomputable def M (p : ℝ) (i : J) (g : Cube J → ℝ) (x : Cube J) : ℝ :=
  ((if x i then (1 : ℝ) else 0) - p) * D i g x

theorem coef_M_mem (p : ℝ) {i : J} {S : Finset J} (h : i ∈ S) (g : Cube J → ℝ) :
    coef p (M p i g) S = coef p g S := by
  unfold coef
  rw [expect_split p i, expect_split p i]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [M, D_update, chi_update_mem p h, Function.update_self, ↓reduceIte,
    Bool.false_eq_true]
  simp only [D]
  ring

theorem coef_M_notMem (p : ℝ) {i : J} {S : Finset J} (h : i ∉ S) (g : Cube J → ℝ) :
    coef p (M p i g) S = 0 := by
  unfold coef
  rw [expect_split p i]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro x _
  simp only [M, D_update, chi_update_notMem p h, Function.update_self, ↓reduceIte,
    Bool.false_eq_true]
  ring

theorem expect_M_sq (p : ℝ) (i : J) (g : Cube J → ℝ) :
    expect p (fun x => M p i g x ^ 2) = p * (1 - p) * expect p (fun x => D i g x ^ 2) := by
  have e1 := expect_split p i (fun x => M p i g x ^ 2)
  have e2 := expect_split p i (fun x => D i g x ^ 2)
  rw [e1, e2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [M, D_update, Function.update_self, ↓reduceIte, Bool.false_eq_true]
  ring

theorem sum_mem_coef_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Cube J → Bool) (i : J) :
    ∑ S ∈ (Finset.univ : Finset (Finset J)).filter (fun S => i ∈ S), coef p (val f) S ^ 2
      = p * (1 - p) * influence p f i := by
  rw [Finset.sum_filter]
  have h1 : ∑ S : Finset J, (if i ∈ S then coef p (val f) S ^ 2 else 0)
      = ∑ S, coef p (M p i (val f)) S ^ 2 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte]
      rw [coef_M_mem p h]
    · simp only [h, ↓reduceIte]
      rw [coef_M_notMem p h]
      ring
  rw [h1, parseval J p hp0 hp1, expect_M_sq]
  congr 1
  unfold influence
  congr 1
  funext x
  simp only [D, val]
  cases f (Function.update x i true) <;> cases f (Function.update x i false) <;> simp

theorem weighted : Influence.StmtWeighted := by
  intro J _ _ p hp0 hp1 f
  calc ∑ S : Finset J, (S.card : ℝ) * coef p (val f) S ^ 2
      = ∑ S : Finset J, ∑ i : J, (if i ∈ S then coef p (val f) S ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : J, ∑ S : Finset J, (if i ∈ S then coef p (val f) S ^ 2 else 0) :=
        Finset.sum_comm
    _ = ∑ i : J, p * (1 - p) * influence p f i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        exact sum_mem_coef_sq hp0 hp1 f i
    _ = p * (1 - p) * totalInfluence p f := by
        rw [totalInfluence, Finset.mul_sum]

end Influence.Fourier

#print axioms Influence.Fourier.parseval
#print axioms Influence.Fourier.var_eq
#print axioms Influence.Fourier.weighted
