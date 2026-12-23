import F235.Clauses

/-!
# The potential for killing assignment sets (Section 2 of the paper)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n : ℕ}

/-- The power `x ^ (3/2)`. -/
def pw (x : ℝ) : ℝ := x ^ (3 / 2 : ℝ)

lemma pw_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pw x := Real.rpow_nonneg hx _

lemma pw_zero : pw 0 = 0 := by
  unfold pw; exact Real.zero_rpow (by norm_num)

lemma pw_one : pw 1 = 1 := by simp [pw]

lemma pw_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : pw x ≤ pw y :=
  Real.rpow_le_rpow hx h (by norm_num)

lemma pw_eq {x : ℝ} (hx : 0 ≤ x) : pw x = x * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, pw_zero]; simp
  · rw [pw, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
      Real.rpow_one]

lemma pw_mul_self {x : ℝ} (hx : 0 ≤ x) : pw x * pw x = x ^ 3 := by
  rw [pw_eq hx]
  calc x * Real.sqrt x * (x * Real.sqrt x) = x * x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x ^ 3 := by rw [Real.mul_self_sqrt hx]; ring

lemma pw_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : pw (x * y) = pw x * pw y :=
  Real.mul_rpow hx hy

lemma pw_le_one {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : pw x ≤ 1 :=
  Real.rpow_le_one hx h (by norm_num)

lemma pw_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    pw (avg f) ≤ avg (fun x => pw (f x)) := by
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h := (convexOn_rpow (p := 3 / 2) (by norm_num)).map_sum_le (t := Finset.univ)
    (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity)
    (by simp [Finset.card_univ]) (fun i _ => hf i)
  simp only [smul_eq_mul] at h
  have e1 : avg f = ∑ x, (Fintype.card α : ℝ)⁻¹ * f x := by
    rw [avg, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => div_eq_inv_mul _ _
  have e2 : avg (fun x => pw (f x)) = ∑ x, (Fintype.card α : ℝ)⁻¹ * pw (f x) := by
    rw [avg, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => div_eq_inv_mul _ _
  rw [e1, e2]
  exact h

lemma pw_sum_le (d : ℕ) (hd : 1 ≤ d) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) :
    pw (∑ j ∈ range d, a j) ≤ Real.sqrt d * ∑ j ∈ range d, pw (a j) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := (convexOn_rpow (p := 3 / 2) (by norm_num)).map_sum_le (t := range d)
    (w := fun _ : ℕ => (d : ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => ha i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have h' : pw ((d : ℝ)⁻¹ * ∑ j ∈ range d, a j) ≤ (d : ℝ)⁻¹ * ∑ j ∈ range d, pw (a j) := h
  have e : ∑ j ∈ range d, a j = (d : ℝ) * ((d : ℝ)⁻¹ * ∑ j ∈ range d, a j) := by
    field_simp
  have hs : 0 ≤ (d : ℝ)⁻¹ * ∑ j ∈ range d, a j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ha j)
  rw [e, pw_mul hd0.le hs, pw_eq hd0.le]
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  calc (d : ℝ) * Real.sqrt d * pw ((d : ℝ)⁻¹ * ∑ j ∈ range d, a j)
      ≤ (d : ℝ) * Real.sqrt d * ((d : ℝ)⁻¹ * ∑ j ∈ range d, pw (a j)) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
    _ = Real.sqrt d * ∑ j ∈ range d, pw (a j) := by field_simp

/-- Indicator that an assignment set is empty (`q_0`). -/
def kill0 (S : Finset (Asg n)) : ℝ := if S = ∅ then 1 else 0

lemma kill0_nonneg (S : Finset (Asg n)) : 0 ≤ kill0 S := by
  unfold kill0; split_ifs <;> norm_num

lemma kill0_le_one (S : Finset (Asg n)) : kill0 S ≤ 1 := by
  unfold kill0; split_ifs <;> norm_num

/-- Average of `g` after adding one uniform `k`-clause on `U`. -/
def Qop (U : Finset (Fin n)) (k : ℕ) (g : Finset (Asg n) → ℝ) : Finset (Asg n) → ℝ :=
  fun S => avg fun c : Cl U k => g (restr S c.1)

/-- `q_j(S)`: probability that `j` uniform 2-clauses on `U` kill `S`. -/
def q (U : Finset (Fin n)) (j : ℕ) : Finset (Asg n) → ℝ := (Qop U 2)^[j] kill0

/-- The potential `P_d(S)`. -/
def Pot (U : Finset (Fin n)) (d : ℕ) (S : Finset (Asg n)) : ℝ := ∑ j ∈ range d, q U j S

section ops
variable (U : Finset (Fin n)) (k : ℕ)

lemma Qop_sub (f g : Finset (Asg n) → ℝ) :
    Qop U k (fun S => f S - g S) = fun S => Qop U k f S - Qop U k g S := by
  funext S; simp only [Qop, avg_sub]

lemma Qop_mono {f g : Finset (Asg n) → ℝ} (h : ∀ S, f S ≤ g S) (S : Finset (Asg n)) :
    Qop U k f S ≤ Qop U k g S := avg_mono fun _ => h _

lemma Qop_nonneg {f : Finset (Asg n) → ℝ} (h : ∀ S, 0 ≤ f S) (S : Finset (Asg n)) :
    0 ≤ Qop U k f S := avg_nonneg fun _ => h _

lemma Qop_affine [Nonempty (Cl U k)] (f : Finset (Asg n) → ℝ) (a b : ℝ) :
    Qop U k (fun S => a * f S + b) = fun S => a * Qop U k f S + b := by
  funext S; simp only [Qop, avg_add, avg_const_mul, avg_const]

lemma Qop_comm (k' : ℕ) (g : Finset (Asg n) → ℝ) :
    Qop U k (Qop U k' g) = Qop U k' (Qop U k g) := by
  funext S
  simp only [Qop]
  rw [avg_comm]
  congr 1; funext c; congr 1; funext c'
  rw [restr_comm]

lemma Qop_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Asg n) → ℝ) :
    Qop U k (fun S => ∑ i ∈ s, f i S) = fun S => ∑ i ∈ s, Qop U k (f i) S := by
  funext S; simp only [Qop, avg_sum]

lemma iter_sub (j : ℕ) (f g : Finset (Asg n) → ℝ) :
    (Qop U k)^[j] (fun S => f S - g S) = fun S => (Qop U k)^[j] f S - (Qop U k)^[j] g S := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply']; rw [ih, Qop_sub]

lemma iter_mono (j : ℕ) {f g : Finset (Asg n) → ℝ} (h : ∀ S, f S ≤ g S) :
    ∀ S, (Qop U k)^[j] f S ≤ (Qop U k)^[j] g S := by
  induction j with
  | zero => exact h
  | succ j ih => simp only [Function.iterate_succ_apply']; exact Qop_mono U k ih

lemma iter_nonneg (j : ℕ) {f : Finset (Asg n) → ℝ} (h : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ (Qop U k)^[j] f S := by
  induction j with
  | zero => exact h
  | succ j ih => simp only [Function.iterate_succ_apply']; exact Qop_nonneg U k ih

lemma iter_affine [Nonempty (Cl U k)] (j : ℕ) (f : Finset (Asg n) → ℝ) (a b : ℝ) :
    (Qop U k)^[j] (fun S => a * f S + b) = fun S => a * (Qop U k)^[j] f S + b := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply']; rw [ih, Qop_affine]

lemma iter_comm (k' : ℕ) (j : ℕ) (g : Finset (Asg n) → ℝ) :
    Qop U k' ((Qop U k)^[j] g) = (Qop U k)^[j] (Qop U k' g) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply']; rw [Qop_comm, ih]

lemma iter_pw_le [Nonempty (Cl U k)] (j : ℕ) {f : Finset (Asg n) → ℝ} (h : ∀ S, 0 ≤ f S) :
    ∀ S, pw ((Qop U k)^[j] f S) ≤ (Qop U k)^[j] (fun S => pw (f S)) S := by
  induction j with
  | zero => intro S; exact le_rfl
  | succ j ih =>
    intro S
    simp only [Function.iterate_succ_apply']
    calc pw (Qop U k ((Qop U k)^[j] f) S)
        ≤ avg (fun c : Cl U k => pw ((Qop U k)^[j] f (restr S c.1))) :=
          pw_avg_le _ (fun c => iter_nonneg U k j h _)
      _ ≤ Qop U k ((Qop U k)^[j] (fun S => pw (f S))) S := avg_mono fun c => ih _

end ops

section qfacts
variable (U : Finset (Fin n))

lemma q_zero (S : Finset (Asg n)) : q U 0 S = kill0 S := rfl

lemma q_succ (j : ℕ) : q U (j + 1) = Qop U 2 (q U j) := by
  unfold q; exact funext fun S => by rw [Function.iterate_succ_apply']

lemma q_succ' (j : ℕ) : q U (j + 1) = (Qop U 2)^[j] (Qop U 2 kill0) := by
  unfold q; rw [Function.iterate_succ_apply]

lemma q_nonneg (j : ℕ) (S : Finset (Asg n)) : 0 ≤ q U j S :=
  iter_nonneg U 2 j kill0_nonneg S

lemma q_le_one (j : ℕ) (S : Finset (Asg n)) : q U j S ≤ 1 := by
  induction j generalizing S with
  | zero => exact kill0_le_one S
  | succ j ih => rw [q_succ]; exact avg_le_of_le zero_le_one fun c => ih _

lemma q_anti (j : ℕ) {S S' : Finset (Asg n)} (h : S ⊆ S') : q U j S' ≤ q U j S := by
  induction j generalizing S S' with
  | zero =>
    simp only [q_zero, kill0]
    by_cases hS' : S' = ∅
    · have : S = ∅ := Finset.subset_empty.mp (hS' ▸ h)
      simp [hS', this]
    · rw [if_neg hS']; split_ifs <;> norm_num
  | succ j ih =>
    rw [q_succ]
    exact avg_mono fun c => ih (restr_mono h c.1)

lemma kill0_le_Qop [Nonempty (Cl U 2)] (S : Finset (Asg n)) : kill0 S ≤ Qop U 2 kill0 S := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Qop, restr_empty, avg_const]; exact le_rfl
  · simp only [kill0, if_neg hS]
    exact Qop_nonneg U 2 kill0_nonneg S

lemma q_mono_succ [Nonempty (Cl U 2)] (j : ℕ) (S : Finset (Asg n)) : q U j S ≤ q U (j + 1) S := by
  rw [q_succ']
  exact iter_mono U 2 j (kill0_le_Qop U) S

lemma q_mono [Nonempty (Cl U 2)] {j j' : ℕ} (h : j ≤ j') (S : Finset (Asg n)) :
    q U j S ≤ q U j' S := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (q_mono_succ U _ S)

lemma Pot_nonneg (d : ℕ) (S : Finset (Asg n)) : 0 ≤ Pot U d S :=
  Finset.sum_nonneg fun j _ => q_nonneg U j S

lemma Pot_le (d : ℕ) (S : Finset (Asg n)) : Pot U d S ≤ d := by
  unfold Pot
  calc ∑ j ∈ range d, q U j S ≤ ∑ j ∈ range d, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => q_le_one U j S
    _ = d := by simp

lemma Pot_anti (d : ℕ) {S S' : Finset (Asg n)} (h : S ⊆ S') : Pot U d S' ≤ Pot U d S :=
  Finset.sum_le_sum fun j _ => q_anti U j h

end qfacts

/-- The one-clause killing probability. -/
lemma Qop_kill0_sub (U : Finset (Fin n)) (k : ℕ) [Nonempty (Cl U k)] (S : Finset (Asg n)) :
    Qop U k kill0 S - kill0 S
      = if S = ∅ then 0
        else ((dead U S).card.choose k : ℝ) / (2 ^ k * (U.card.choose k : ℝ)) := by
  by_cases hS : S = ∅
  · subst hS
    simp only [Qop, restr_empty, avg_const, if_true, sub_self]
  · rw [if_neg hS]
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    simp only [kill0, if_neg hS, sub_zero, Qop, avg]
    rw [Finset.sum_boole, card_killers U k hne, card_Cl]
    push_cast
    rfl

lemma cast_choose_three (m : ℕ) : (m.choose 3 : ℝ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

/-- Numerical form of the one-clause comparison (Lemma 2.1). -/
lemma one_clause_num (b u : ℕ) (hbu : b ≤ u) (hu : 3 ≤ u) :
    pw ((b.choose 2 : ℝ) / (2 ^ 2 * (u.choose 2 : ℝ)))
      ≤ 3 * ((b.choose 3 : ℝ) / (2 ^ 3 * (u.choose 3 : ℝ))) + 1 / (u : ℝ) ^ 3 := by
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hbu' : (b : ℝ) ≤ u := by exact_mod_cast hbu
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h3nn : 0 ≤ 3 * ((b.choose 3 : ℝ) / (2 ^ 3 * (u.choose 3 : ℝ))) := by positivity
  have hunn : 0 ≤ 1 / (u : ℝ) ^ 3 := by positivity
  rcases Nat.lt_or_ge b 2 with hb | hb
  · have : b.choose 2 = 0 := Nat.choose_eq_zero_of_lt hb
    rw [this]; simp only [Nat.cast_zero, zero_div, pw_zero]; linarith
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · subst hb
    have h22 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by simp
    rw [h22]
    have e : (1 : ℝ) / (2 ^ 2 * (u.choose 2 : ℝ)) ≤ (1 / (u : ℝ)) ^ 2 := by
      rw [Nat.cast_choose_two]
      have hpos : (0 : ℝ) < 2 ^ 2 * ((u : ℝ) * (u - 1) / 2) := by nlinarith
      rw [div_pow, one_pow, div_le_div_iff₀ hpos (by positivity)]
      nlinarith
    have hx : 0 ≤ (1 : ℝ) / (2 ^ 2 * (u.choose 2 : ℝ)) := by positivity
    have h1 := pw_mono hx e
    have h2 : pw ((1 / (u : ℝ)) ^ 2) = 1 / (u : ℝ) ^ 3 := by
      have hq : (0 : ℝ) ≤ 1 / u := by positivity
      rw [pw_eq (by positivity), Real.sqrt_sq hq]; ring
    linarith
  · have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    set x : ℝ := (b.choose 2 : ℝ) / (2 ^ 2 * (u.choose 2 : ℝ)) with hxdef
    have hxe : x = (b * (b - 1)) / (4 * (u * (u - 1))) := by
      rw [hxdef, Nat.cast_choose_two, Nat.cast_choose_two]; field_simp; ring
    have hx0 : 0 ≤ x := by rw [hxdef]; positivity
    have hye : (b.choose 3 : ℝ) / (2 ^ 3 * (u.choose 3 : ℝ))
        = x * ((b - 2) / (2 * (u - 2))) := by
      rw [hxe, cast_choose_three, cast_choose_three]
      have : (u : ℝ) - 2 ≠ 0 := by linarith
      have : (u : ℝ) - 1 ≠ 0 := by linarith
      have : (u : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hsq : Real.sqrt x ≤ b / (2 * u) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [hxe, div_pow, div_le_div_iff₀ (by nlinarith) (by positivity)]
      have : (b : ℝ) * (b - 1) * u ≤ b * b * (u - 1) := by nlinarith
      nlinarith
    have hfrac : (b : ℝ) / (2 * u) ≤ 3 * ((b - 2) / (2 * (u - 2))) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rw [pw_eq hx0, hye]
    calc x * Real.sqrt x ≤ x * (3 * ((b - 2) / (2 * (u - 2)))) :=
          mul_le_mul_of_nonneg_left (hsq.trans hfrac) hx0
      _ = 3 * (x * ((b - 2) / (2 * (u - 2)))) := by ring
      _ ≤ _ := by linarith

/-- Potential drift (Lemma 2.2). -/
theorem potential_drift (U : Finset (Fin n)) (hU : 3 ≤ U.card) (d : ℕ) (hd : 1 ≤ d)
    (S : Finset (Asg n)) :
    (if S = ∅ then 0 else pw (q U d S))
      ≤ Real.sqrt d * (3 * (Qop U 3 (Pot U d) S - Pot U d S) + d / (U.card : ℝ) ^ 3) := by
  have h2 : Nonempty (Cl U 2) := Cl_nonempty (by omega)
  have h3 : Nonempty (Cl U 3) := Cl_nonempty hU
  set δ2 : Finset (Asg n) → ℝ := fun Y => Qop U 2 kill0 Y - kill0 Y with hδ2
  set δ3 : Finset (Asg n) → ℝ := fun Y => Qop U 3 kill0 Y - kill0 Y with hδ3
  have hδ2nn : ∀ Y, 0 ≤ δ2 Y := fun Y => sub_nonneg.mpr (kill0_le_Qop U Y)
  have hA : ∀ Y, pw (δ2 Y) ≤ 3 * δ3 Y + 1 / (U.card : ℝ) ^ 3 := by
    intro Y
    simp only [hδ2, hδ3]
    rw [Qop_kill0_sub, Qop_kill0_sub]
    by_cases hY : Y = ∅
    · simp only [hY, if_true, pw_zero]; positivity
    · simp only [if_neg hY]
      exact one_clause_num _ _ (card_dead_le U (Finset.nonempty_iff_ne_empty.mpr hY)) hU
  have hB : ∀ j S, q U (j + 1) S - q U j S = (Qop U 2)^[j] δ2 S := by
    intro j S
    rw [q_succ', hδ2, iter_sub]; rfl
  have hC : ∀ j S, Qop U 3 (q U j) S - q U j S = (Qop U 2)^[j] δ3 S := by
    intro j S
    rw [hδ3, iter_sub]
    show Qop U 3 ((Qop U 2)^[j] kill0) S - _ = _
    rw [iter_comm]; rfl
  have hD : ∀ j S, pw (q U (j + 1) S - q U j S)
      ≤ 3 * (Qop U 3 (q U j) S - q U j S) + 1 / (U.card : ℝ) ^ 3 := by
    intro j S
    rw [hB, hC]
    calc pw ((Qop U 2)^[j] δ2 S) ≤ (Qop U 2)^[j] (fun Y => pw (δ2 Y)) S :=
          iter_pw_le U 2 j hδ2nn S
      _ ≤ (Qop U 2)^[j] (fun Y => 3 * δ3 Y + 1 / (U.card : ℝ) ^ 3) S := iter_mono U 2 j hA S
      _ = 3 * (Qop U 2)^[j] δ3 S + 1 / (U.card : ℝ) ^ 3 := by rw [iter_affine]
  have hsum : Qop U 3 (Pot U d) S - Pot U d S
      = ∑ j ∈ range d, (Qop U 3 (q U j) S - q U j S) := by
    have : Pot U d = fun S => ∑ j ∈ range d, q U j S := rfl
    rw [this, Qop_sum, Finset.sum_sub_distrib]
  have hrhs : 0 ≤ Real.sqrt d * (3 * (Qop U 3 (Pot U d) S - Pot U d S) + d / (U.card : ℝ) ^ 3) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    have : 0 ≤ Qop U 3 (Pot U d) S - Pot U d S := by
      rw [hsum]
      apply Finset.sum_nonneg
      intro j _
      rw [hC]
      exact iter_nonneg U 2 j (fun Y => by
        show 0 ≤ Qop U 3 kill0 Y - kill0 Y
        rw [Qop_kill0_sub]; split_ifs <;> positivity) S
    positivity
  by_cases hS : S = ∅
  · rw [if_pos hS]; exact hrhs
  rw [if_neg hS]
  have htel : q U d S = ∑ j ∈ range d, (q U (j + 1) S - q U j S) := by
    rw [Finset.sum_range_sub (fun j => q U j S), q_zero, kill0, if_neg hS, sub_zero]
  rw [htel]
  calc pw (∑ j ∈ range d, (q U (j + 1) S - q U j S))
      ≤ Real.sqrt d * ∑ j ∈ range d, pw (q U (j + 1) S - q U j S) :=
        pw_sum_le d hd _ (fun j => sub_nonneg.mpr (q_mono_succ U j S))
    _ ≤ Real.sqrt d * ∑ j ∈ range d,
          (3 * (Qop U 3 (q U j) S - q U j S) + 1 / (U.card : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hD j S) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range]
        simp only [nsmul_eq_mul]; ring

end

end F235
