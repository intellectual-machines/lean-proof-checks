import Influence.Defs

/-!
Manuscript Lemma 2.1 (low-degree mass): `StmtLow` from `StmtParseval`, `StmtVar`, `StmtHyper`.
(`StmtWeighted` is accepted as a hypothesis but is not needed.)
-/
open Finset BigOperators

namespace Influence.Low

open Influence

section
variable {J : Type} [Fintype J] [DecidableEq J]

lemma sig_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < sig p :=
  Real.sqrt_pos.mpr (mul_pos hp0 (by linarith))

lemma sig_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sig p ^ 2 = p * (1 - p) :=
  Real.sq_sqrt (mul_nonneg hp0.le (by linarith))

lemma weight_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Cube J) : 0 ≤ weight p x := by
  unfold weight
  exact Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith)

lemma expect_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (F : Cube J → ℝ) (hF : ∀ x, 0 ≤ F x) :
    0 ≤ expect p F :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (weight_nonneg hp0 hp1 x) (hF x))

/-- one-coordinate weight -/
noncomputable def qq (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p
/-- one-coordinate character -/
noncomputable def cc (p : ℝ) (b : Bool) : ℝ := ((if b then (1 : ℝ) else 0) - p) / sig p

lemma qq_true (p : ℝ) : qq p true = p := by simp [qq]
lemma qq_false (p : ℝ) : qq p false = 1 - p := by simp [qq]
lemma cc_true (p : ℝ) : cc p true = (1 - p) / sig p := by simp [cc]
lemma cc_false (p : ℝ) : cc p false = (0 - p) / sig p := by simp [cc]

noncomputable def phi (p : ℝ) (S T : Finset J) (i : J) (b : Bool) : ℝ :=
  qq p b * ((if i ∈ S then cc p b else 1) * (if i ∈ T then cc p b else 1))

/-- Orthonormality of the characters. -/
lemma chi_orth {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset J) :
    expect p (fun x => chi p S x * chi p T x) = if S = T then 1 else 0 := by
  have hσ := sig_pos hp0 hp1
  have hσ2 := sig_sq hp0 hp1
  have hp0' : p ≠ 0 := hp0.ne'
  have hp1' : 1 - p ≠ 0 := by linarith
  have e : sig p * sig p = p * (1 - p) := by rw [← sq]; exact hσ2
  have hA : p * ((1 - p) / sig p * ((1 - p) / sig p))
      + (1 - p) * ((0 - p) / sig p * ((0 - p) / sig p)) = 1 := by
    rw [div_mul_div_comm, div_mul_div_comm, e]
    field_simp
    ring
  have hB : p * ((1 - p) / sig p) + (1 - p) * ((0 - p) / sig p) = 0 := by ring
  have hS : ∀ x : Cube J, chi p S x = ∏ i, (if i ∈ S then cc p (x i) else 1) :=
    fun x => (Fintype.prod_ite_mem S _).symm
  have hT : ∀ x : Cube J, chi p T x = ∏ i, (if i ∈ T then cc p (x i) else 1) :=
    fun x => (Fintype.prod_ite_mem T _).symm
  have h1 : expect p (fun x => chi p S x * chi p T x) = ∏ i, ∑ b, phi p S T i b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    unfold expect
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show weight p x * (chi p S x * chi p T x) = _
    rw [hS x, hT x]
    unfold weight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  have h2a : ∀ i, (i ∈ S ↔ i ∈ T) → ∑ b, phi p S T i b = 1 := by
    intro i h
    rw [Fintype.sum_bool]
    unfold phi
    rw [qq_true, qq_false, cc_true, cc_false]
    by_cases hi : i ∈ S
    · have hi' : i ∈ T := h.mp hi
      simp only [hi, hi', ↓reduceIte]
      exact hA
    · have hi' : i ∉ T := fun t => hi (h.mpr t)
      simp only [hi, hi', ↓reduceIte]
      ring
  have h2b : ∀ i, ¬ (i ∈ S ↔ i ∈ T) → ∑ b, phi p S T i b = 0 := by
    intro i h
    rw [Fintype.sum_bool]
    unfold phi
    rw [qq_true, qq_false, cc_true, cc_false]
    by_cases hi : i ∈ S
    · have hi' : i ∉ T := fun t => h ⟨fun _ => t, fun _ => hi⟩
      simp only [hi, hi', ↓reduceIte]
      linarith [hB]
    · have hi' : i ∈ T := by
        by_contra t
        exact h ⟨fun s => absurd s hi, fun s => absurd s t⟩
      simp only [hi, hi', ↓reduceIte]
      linarith [hB]
  rw [h1]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    exact Finset.prod_eq_one (fun i _ => h2a i Iff.rfl)
  · simp only [hST, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hcon
      exact hST (Finset.ext (fun i => not_not.mp (not_exists.mp hcon i)))
    exact Finset.prod_eq_zero (mem_univ i) (h2b i hi)

/-- Pairing the points `x[i:=1]`, `x[i:=0]`. -/
lemma sum_halves (i : J) (Ψ : Cube J → ℝ) :
    2 * ∑ x, Ψ x = ∑ x, (Ψ (Function.update x i true) + Ψ (Function.update x i false)) := by
  have hτ : Function.Involutive (fun x : Cube J => Function.update x i (!x i)) := by
    intro x
    simp
  have h1 : ∑ x : Cube J, Ψ (Function.update x i (!x i)) = ∑ x, Ψ x :=
    Equiv.sum_comp hτ.toPerm Ψ
  have h2 : ∀ x : Cube J, Ψ x + Ψ (Function.update x i (!x i))
      = Ψ (Function.update x i true) + Ψ (Function.update x i false) := by
    intro x
    rcases Bool.eq_false_or_eq_true (x i) with hx | hx
    · have e1 : Function.update x i true = x := by
        rw [← hx, Function.update_eq_self]
      rw [hx, e1]
      rfl
    · have e1 : Function.update x i false = x := by
        rw [← hx, Function.update_eq_self]
      rw [hx, e1, add_comm]
      rfl
  calc 2 * ∑ x, Ψ x = ∑ x, Ψ x + ∑ x : Cube J, Ψ (Function.update x i (!x i)) := by
        rw [h1]; ring
    _ = ∑ x : Cube J, (Ψ x + Ψ (Function.update x i (!x i))) := Finset.sum_add_distrib.symm
    _ = _ := Finset.sum_congr rfl (fun x _ => h2 x)

lemma weight_update (p : ℝ) (i : J) (x : Cube J) (b : Bool) :
    weight p (Function.update x i b)
      = qq p b * ∏ j ∈ univ.erase i, (if x j then p else 1 - p) := by
  unfold weight
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl
    (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

lemma expect_update (p : ℝ) (i : J) (F : Cube J → ℝ) :
    expect p F = expect p
      (fun x => p * F (Function.update x i true) + (1 - p) * F (Function.update x i false)) := by
  have h : 2 * expect p F = 2 * expect p
      (fun x => p * F (Function.update x i true) + (1 - p) * F (Function.update x i false)) := by
    unfold expect
    rw [sum_halves i, sum_halves i]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [weight_update, Function.update_idem, qq_true, qq_false]
    ring
  linarith

lemma chi_update (p : ℝ) (A : Finset J) (i : J) (hi : i ∉ A) (x : Cube J) (b : Bool) :
    chi p A (Function.update x i b) = chi p A x := by
  unfold chi
  exact Finset.prod_congr rfl
    (fun j hj => by rw [Function.update_of_ne (fun h => hi (by rw [← h]; exact hj))])

lemma chi_insert (p : ℝ) (A : Finset J) (i : J) (hi : i ∉ A) (x : Cube J) :
    chi p (insert i A) x = cc p (x i) * chi p A x := by
  unfold chi
  rw [Finset.prod_insert hi]
  rfl

/-- The discrete derivative in coordinate `i`. -/
def D (f : Cube J → Bool) (i : J) (x : Cube J) : ℝ :=
  val f (Function.update x i true) - val f (Function.update x i false)

lemma D_sq (f : Cube J → Bool) (i : J) (x : Cube J) :
    D f i x ^ 2
      = if f (Function.update x i true) ≠ f (Function.update x i false) then 1 else 0 := by
  unfold D val
  cases f (Function.update x i true) <;> cases f (Function.update x i false) <;> norm_num

lemma D_cube (f : Cube J → Bool) (i : J) (x : Cube J) : D f i x ^ 3 = D f i x := by
  unfold D val
  cases f (Function.update x i true) <;> cases f (Function.update x i false) <;> norm_num

/-- The difference identity. -/
lemma coef_insert {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Cube J → Bool) (i : J)
    (A : Finset J) (hi : i ∉ A) :
    coef p (val f) (insert i A) = sig p * coef p (D f i) A := by
  have hσ := sig_pos hp0 hp1
  have hσ2 := sig_sq hp0 hp1
  have key : p * (1 - p) / sig p = sig p := by
    rw [← hσ2, sq, mul_div_assoc, div_self hσ.ne', mul_one]
  unfold coef
  rw [expect_update p i]
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [chi_insert p A i hi, chi_update p A i hi, Function.update_self, D, cc_true, cc_false]
  linear_combination (weight p x * chi p A x *
    (val f (Function.update x i true) - val f (Function.update x i false))) * key

/-- A combination of characters. -/
noncomputable def proj (p : ℝ) (K : Finset (Finset J)) (a : Finset J → ℝ) (x : Cube J) : ℝ :=
  ∑ S ∈ K, a S * chi p S x

lemma coef_proj {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (K : Finset (Finset J)) (a : Finset J → ℝ)
    (T : Finset J) : coef p (proj p K a) T = if T ∈ K then a T else 0 := by
  calc coef p (proj p K a) T
      = ∑ x, ∑ S ∈ K, a S * (weight p x * (chi p S x * chi p T x)) := by
        unfold coef expect proj
        refine Finset.sum_congr rfl (fun x _ => ?_)
        show weight p x * ((∑ S ∈ K, a S * chi p S x) * chi p T x) = _
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun S _ => by ring)
    _ = ∑ S ∈ K, a S * expect p (fun x => chi p S x * chi p T x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        unfold expect
        rw [Finset.mul_sum]
    _ = ∑ S ∈ K, a S * (if S = T then 1 else 0) :=
        Finset.sum_congr rfl (fun S _ => by rw [chi_orth hp0 hp1])
    _ = if T ∈ K then a T else 0 := by simp

/-- Low-degree mass of a `{-1,0,1}`-valued function (projection estimate, squared form). -/
lemma lowmass (hP : StmtParseval) (hH : StmtHyper) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (K : Finset (Finset J)) (R : ℝ) (hK : ∀ S ∈ K, (4 / sig p) ^ (2 * S.card) ≤ R)
    (g : Cube J → ℝ) (hg : ∀ x, g x ^ 3 = g x) :
    (∑ S ∈ K, coef p g S ^ 2) ^ 2 ≤ R ^ 2 * expect p (fun x => g x ^ 2) ^ 3 := by
  have hσ := sig_pos hp0 hp1
  have hw := fun x : Cube J => weight_nonneg hp0 hp1 x
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ S ∈ K, coef p g S ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact Finset.sum_nonneg (fun S _ => sq_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A, A = expect p (fun x => g x ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact expect_nonneg hp0 hp1 _ (fun x => sq_nonneg _)
  rw [← hL, ← hA]
  -- the two auxiliary functions
  obtain ⟨u, hu⟩ : ∃ u : Cube J → ℝ, u = proj p K (coef p g) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Cube J → ℝ,
      h = proj p K (fun S => (4 / sig p) ^ S.card * coef p g S) := ⟨_, rfl⟩
  have hcoef : ∀ T, coef p h T = if T ∈ K then (4 / sig p) ^ T.card * coef p g T else 0 := by
    intro T
    rw [hh, coef_proj hp0 hp1]
  have hnoise : ∀ x, noise p (sig p / 4) h x = u x := by
    intro x
    unfold noise
    rw [hu]
    unfold proj
    rw [← Fintype.sum_ite_mem K]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [hcoef T]
    split_ifs
    · have e1 : sig p / 4 * (4 / sig p) = 1 := by field_simp
      have e2 : (sig p / 4) ^ T.card * (4 / sig p) ^ T.card = 1 := by
        rw [← mul_pow, e1, one_pow]
      linear_combination (coef p g T * chi p T x) * e2
    · simp
  have hR0 : 0 ≤ R ∨ K = ∅ := by
    rcases K.eq_empty_or_nonempty with h0 | ⟨S, hS⟩
    · exact Or.inr h0
    · exact Or.inl (le_trans (by positivity) (hK S hS))
  have hEh : expect p (fun x => h x ^ 2) ≤ R * L := by
    rw [← hP J p hp0 hp1 h, hL, Finset.mul_sum, ← Fintype.sum_ite_mem K]
    refine Finset.sum_le_sum (fun T _ => ?_)
    rw [hcoef T]
    split_ifs with hT
    · calc ((4 / sig p) ^ T.card * coef p g T) ^ 2
          = (4 / sig p) ^ (2 * T.card) * coef p g T ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm T.card 2]
        _ ≤ R * coef p g T ^ 2 := mul_le_mul_of_nonneg_right (hK T hT) (sq_nonneg _)
    · simp
  have hEh0 : 0 ≤ expect p (fun x => h x ^ 2) :=
    expect_nonneg hp0 hp1 _ (fun x => sq_nonneg _)
  have hu4 : expect p (fun x => u x ^ 4) ≤ (R * L) ^ 2 := by
    have := hH J p hp0 hp1 h
    simp only [hnoise] at this
    exact this.trans (pow_le_pow_left₀ hEh0 hEh 2)
  -- L = E[g u]
  have hLu : L = ∑ x, weight p x * g x ^ 2 * (g x * u x) := by
    symm
    calc ∑ x, weight p x * g x ^ 2 * (g x * u x)
        = ∑ x, ∑ S ∈ K, coef p g S * (weight p x * (g x * chi p S x)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have e : weight p x * g x ^ 2 * (g x * u x) = weight p x * g x * u x := by
            linear_combination (weight p x * u x) * hg x
          rw [e, hu]
          unfold proj
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun S _ => by ring)
      _ = ∑ S ∈ K, coef p g S * coef p g S := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [← Finset.mul_sum]
          rfl
      _ = L := by
          rw [hL]
          exact Finset.sum_congr rfl (fun S _ => (sq _).symm)
  have hAsum : A = ∑ x, weight p x * g x ^ 2 := hA
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ x, weight p x * g x ^ 2 * (g x * u x) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ x, weight p x * g x ^ 2 * (g x * u x) ^ 4 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (sq_nonneg _))
  have cs1 : L ^ 2 ≤ A * B := by
    rw [hLu, hAsum, hB]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
      (fun x _ => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (sq_nonneg _))
      (fun x _ => le_of_eq (by ring))
  have cs2 : B ^ 2 ≤ A * C := by
    rw [hAsum, hB, hC]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
      (fun x _ => mul_nonneg (mul_nonneg (hw x) (sq_nonneg _)) (by positivity))
      (fun x _ => le_of_eq (by ring))
  have hCle : C ≤ (R * L) ^ 2 := by
    refine le_trans ?_ hu4
    rw [hC]
    unfold expect
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hg2 : g x ^ 2 ≤ 1 := by
      have h0 : g x * (g x ^ 2 - 1) = 0 := by linear_combination hg x
      rcases mul_eq_zero.mp h0 with h1 | h1
      · rw [h1]; norm_num
      · linarith
    have hg6 : g x ^ 2 * (g x * u x) ^ 4 = g x ^ 2 * u x ^ 4 := by
      have : g x ^ 6 = g x ^ 2 := by
        calc g x ^ 6 = (g x ^ 3) ^ 2 := by ring
          _ = g x ^ 2 := by rw [hg x]
      linear_combination (u x ^ 4) * this
    rw [mul_assoc, hg6]
    apply mul_le_mul_of_nonneg_left _ (hw x)
    have hu0 : 0 ≤ u x ^ 4 := by positivity
    nlinarith
  -- combine
  have h4 : L ^ 2 * L ^ 2 ≤ (R ^ 2 * A ^ 3) * L ^ 2 := by
    have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
    calc L ^ 2 * L ^ 2 ≤ (A * B) * (A * B) :=
          mul_le_mul cs1 cs1 (sq_nonneg _) hAB
      _ = A ^ 2 * B ^ 2 := by ring
      _ ≤ A ^ 2 * (A * C) := mul_le_mul_of_nonneg_left cs2 (sq_nonneg _)
      _ ≤ A ^ 2 * (A * (R * L) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCle hA0) (sq_nonneg _)
      _ = (R ^ 2 * A ^ 3) * L ^ 2 := by ring
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : 0 ≤ R ^ 2 * A ^ 3 := by positivity
    simpa using this
  · exact le_of_mul_le_mul_right h4 (by positivity)

end

/-- **Manuscript Lemma 2.1.** (`hW` is not used.) -/
theorem low (hP : Influence.StmtParseval) (hV : Influence.StmtVar)
    (hW : Influence.StmtWeighted) (hH : Influence.StmtHyper) : Influence.StmtLow := by
  intro J _ _ p hp0 hp1 m hm f hinf
  have _ := hW
  have hm0 : 0 < m := by linarith
  have hσ := sig_pos hp0 hp1
  have hσ2 := sig_sq hp0 hp1
  have hσle : sig p ≤ 1 :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
      (by rw [hσ2]; nlinarith [sq_nonneg (p - 1 / 2)])
  have hσ2le : sig p ^ 2 ≤ 1 := by rw [hσ2]; nlinarith [sq_nonneg (p - 1 / 2)]
  -- the base `a = m^{1/16}`
  obtain ⟨a, ha⟩ : ∃ a, a = m ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have ha0 : 0 < a := by linarith
  have ha16 : a ^ 16 = m := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    norm_num
  have hgoal : m ^ (-(1 / 4) : ℝ) = (a ^ 4)⁻¹ := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le, ← Real.rpow_neg hm0.le]
    congr 1
    norm_num
  -- arithmetic: `(4/σ)^{2|S|} ≤ m^{1/16}`
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log (4 / sig p) :=
    Real.log_nonneg (by rw [one_le_div hσ]; linarith)
  have hsl : sig p * Real.log (4 / sig p) ≤ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (4 / sig p) := ⟨_, rfl⟩
    have ht2 : t ^ 2 = 4 / sig p := by rw [ht]; exact Real.sq_sqrt (by positivity)
    have htpos : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (by positivity)
    have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
    have hst : sig p * t ^ 2 = 4 := by rw [ht2]; field_simp
    have hl : Real.log (4 / sig p) = 2 * Real.log t := by
      rw [← ht2, Real.log_pow]; push_cast; ring
    rw [hl]
    nlinarith [mul_nonneg hσ.le (sq_nonneg (t - 2)), mul_le_mul_of_nonneg_left hlogt hσ.le]
  obtain ⟨K, hKdef⟩ : ∃ K : Finset (Finset J), K = (Finset.univ : Finset (Finset J)).filter
      (fun S => (S.card : ℝ) ≤ sig p * Real.log m / 64) := ⟨_, rfl⟩
  have hK : ∀ S ∈ K, (4 / sig p) ^ (2 * S.card) ≤ a := by
    intro S hS
    rw [hKdef, Finset.mem_filter] at hS
    have hn := hS.2
    rw [Real.pow_le_iff_le_log (by positivity) ha0, ha, Real.log_rpow hm0]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn hlog4, mul_le_mul_of_nonneg_right hsl hlm]
  -- low-degree mass of the derivatives
  have hI0 : ∀ i, 0 ≤ influence p f i := fun i =>
    expect_nonneg hp0 hp1 _ (fun x => by split_ifs <;> norm_num)
  have hb : ∀ i, (∑ S ∈ K, coef p (D f i) S ^ 2) ^ 2 ≤ a ^ 2 * influence p f i ^ 3 := by
    intro i
    have h := lowmass hP hH hp0 hp1 K a hK (D f i) (D_cube f i)
    have e : expect p (fun x => D f i x ^ 2) = influence p f i := by
      unfold influence
      exact congrArg _ (funext (fun x => D_sq f i x))
    rw [e] at h
    exact h
  have hL0 : ∀ i, 0 ≤ ∑ S ∈ K, coef p (D f i) S ^ 2 := fun i =>
    Finset.sum_nonneg (fun S _ => sq_nonneg _)
  -- the counting step
  have hc : ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
        (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
      coef p (val f) S ^ 2 ≤ sig p ^ 2 * ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 := by
    calc ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64), coef p (val f) S ^ 2
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
            (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
            ∑ i, (if i ∈ S then coef p (val f) S ^ 2 else 0) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [Finset.mem_filter] at hS
          obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          calc coef p (val f) S ^ 2 = (if i ∈ S then coef p (val f) S ^ 2 else 0) := by
                simp only [hi, ↓reduceIte]
            _ ≤ _ := Finset.single_le_sum
                (f := fun j => if j ∈ S then coef p (val f) S ^ 2 else 0)
                (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
      _ = ∑ i, ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
            (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
            (if i ∈ S then coef p (val f) S ^ 2 else 0) := Finset.sum_comm
      _ ≤ ∑ i, sig p ^ 2 * ∑ S ∈ K, coef p (D f i) S ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← Finset.sum_filter]
          have e : ∀ S ∈ ((Finset.univ : Finset (Finset J)).filter
              (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64)).filter
                (fun S => i ∈ S),
              coef p (val f) S ^ 2 = sig p ^ 2 * coef p (D f i) (S.erase i) ^ 2 := by
            intro S hS
            have hi : i ∈ S := (Finset.mem_filter.mp hS).2
            have h1 := coef_insert hp0 hp1 f i (S.erase i) (by simp)
            rw [Finset.insert_erase hi] at h1
            rw [h1]
            ring
          rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hinj : Set.InjOn (fun S : Finset J => S.erase i)
              ↑(((Finset.univ : Finset (Finset J)).filter
              (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64)).filter
                (fun S => i ∈ S)) := by
            intro S hS T hT hST
            have hSi : i ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
            have hTi : i ∈ T := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
            have hST' : S.erase i = T.erase i := hST
            rw [← Finset.insert_erase hSi, ← Finset.insert_erase hTi, hST']
          rw [← Finset.sum_image (f := fun A => coef p (D f i) A ^ 2) hinj]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro A hA
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
            rw [Finset.mem_filter, Finset.mem_filter] at hS
            rw [hKdef, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, le_trans ?_ hS.1.2.2⟩
            exact_mod_cast Finset.card_erase_le
          · intro A _ _
            exact sq_nonneg _
      _ = sig p ^ 2 * ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 := by rw [Finset.mul_sum]
  -- the trivial bound by the variance
  have hvar : ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
        (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
      coef p (val f) S ^ 2 ≤ 1 / 4 := by
    have h1 : ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64),
        coef p (val f) S ^ 2 ≤ variance p f := by
      rw [hV J p hp0 hp1 f]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
      · intro S _ _
        exact sq_nonneg _
    have h2 : variance p f ≤ 1 / 4 := by
      unfold variance
      have e : expect p (fun x => val f x ^ 2) = expect p (val f) :=
        congrArg (expect p) (funext fun x => by unfold val; split_ifs <;> norm_num)
      rw [e]
      nlinarith [sq_nonneg (expect p (val f) - 1 / 2)]
    exact h1.trans h2
  rw [hgoal]
  have ha4 : 0 < a ^ 4 := by positivity
  by_cases hcase : totalInfluence p f ≤ a ^ 4
  · -- small total influence
    have hLi : ∀ i, ∑ S ∈ K, coef p (D f i) S ^ 2 ≤ influence p f i / a ^ 4 := by
      intro i
      have hi1 : influence p f i * a ^ 16 ≤ a ^ 4 := by
        have := hinf i
        rw [← ha16, le_div_iff₀ (by positivity)] at this
        exact this.trans hcase
      have hi2 : influence p f i * a ^ 12 ≤ 1 := by
        have : influence p f i * a ^ 12 * a ^ 4 ≤ 1 * a ^ 4 := by
          calc influence p f i * a ^ 12 * a ^ 4 = influence p f i * a ^ 16 := by ring
            _ ≤ a ^ 4 := hi1
            _ = 1 * a ^ 4 := (one_mul _).symm
        exact le_of_mul_le_mul_right this ha4
      have h10 : a ^ 10 * influence p f i ≤ 1 := by
        have h1012 : a ^ 10 ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
        calc a ^ 10 * influence p f i ≤ a ^ 12 * influence p f i :=
              mul_le_mul_of_nonneg_right h1012 (hI0 i)
          _ = influence p f i * a ^ 12 := mul_comm _ _
          _ ≤ 1 := hi2
      have hsq : ((∑ S ∈ K, coef p (D f i) S ^ 2) * a ^ 4) ^ 2 ≤ influence p f i ^ 2 := by
        calc ((∑ S ∈ K, coef p (D f i) S ^ 2) * a ^ 4) ^ 2
            = (∑ S ∈ K, coef p (D f i) S ^ 2) ^ 2 * a ^ 8 := by ring
          _ ≤ a ^ 2 * influence p f i ^ 3 * a ^ 8 :=
              mul_le_mul_of_nonneg_right (hb i) (by positivity)
          _ = (a ^ 10 * influence p f i) * influence p f i ^ 2 := by ring
          _ ≤ 1 * influence p f i ^ 2 := mul_le_mul_of_nonneg_right h10 (sq_nonneg _)
          _ = influence p f i ^ 2 := one_mul _
      rw [le_div_iff₀ ha4]
      exact le_of_pow_le_pow_left₀ two_ne_zero (hI0 i) hsq
    have hsum0 : 0 ≤ ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 :=
      Finset.sum_nonneg (fun i _ => hL0 i)
    calc ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ sig p * Real.log m / 64), coef p (val f) S ^ 2
        ≤ sig p ^ 2 * ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 := hc
      _ ≤ 1 * ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 := mul_le_mul_of_nonneg_right hσ2le hsum0
      _ = ∑ i, ∑ S ∈ K, coef p (D f i) S ^ 2 := one_mul _
      _ ≤ ∑ i, influence p f i / a ^ 4 := Finset.sum_le_sum (fun i _ => hLi i)
      _ = (a ^ 4)⁻¹ * totalInfluence p f := by
          unfold totalInfluence
          rw [← Finset.sum_div, div_eq_inv_mul]
  · -- large total influence
    rw [not_le] at hcase
    have : 1 < (a ^ 4)⁻¹ * totalInfluence p f := by
      rw [← div_eq_inv_mul, one_lt_div ha4]
      exact hcase
    linarith

end Influence.Low

#print axioms Influence.Low.low
