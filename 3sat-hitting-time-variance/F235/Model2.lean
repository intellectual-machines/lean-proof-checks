import F235.Model1

/-!
# The resampled model at a fixed exposure: occupation estimate and squared delay
(Section 4 of the paper, Lemma 4.1 – Proposition 4.3)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n L : ℕ}

lemma sq_sum_le (x : Fin L → ℝ) (hx : ∀ m, 0 ≤ x m) :
    (∑ m, x m) ^ 2
      ≤ 2 * ∑ m : Fin L, x m * ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), x s := by
  have h1 : (∑ m, x m) ^ 2 = ∑ m, ∑ s, x m * x s := by rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ m : Fin L, x m * ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), x s
      = ∑ s : Fin L, if m.1 ≤ s.1 then x m * x s else 0 := by
    intro m; rw [Finset.mul_sum, Finset.sum_filter]
  have h3 : ∑ m : Fin L, ∑ s : Fin L, (if s.1 ≤ m.1 then x m * x s else 0)
      = ∑ m : Fin L, ∑ s : Fin L, (if m.1 ≤ s.1 then x m * x s else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have key : ∑ m, ∑ s, x m * x s
      ≤ ∑ m : Fin L, ∑ s : Fin L, (if m.1 ≤ s.1 then x m * x s else 0)
        + ∑ m : Fin L, ∑ s : Fin L, (if s.1 ≤ m.1 then x m * x s else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have := mul_nonneg (hx m) (hx s)
    rcases le_total m.1 s.1 with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  rw [h1]
  simp only [h2]
  linarith

section model
variable (c0 : Finset (Lit n)) (i : Fin L) (ω : Fin L → C3 n)

/-- `X_m = 1_{S_m ≠ ∅} p_m^{3/2}`. -/
def Xs (κ : Fin L → K3 c0) (m : ℕ) : ℝ :=
  if Sset c0 i ω κ m = ∅ then 0
  else pw (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m))

lemma Xs_nonneg (κ : Fin L → K3 c0) (m : ℕ) : 0 ≤ Xs c0 i ω κ m := by
  unfold Xs; split_ifs
  · exact le_rfl
  · exact pw_nonneg (q_nonneg _ _ _)

lemma Xs_le_one (κ : Fin L → K3 c0) (m : ℕ) : Xs c0 i ω κ m ≤ 1 := by
  unfold Xs; split_ifs
  · norm_num
  · exact pw_le_one (q_nonneg _ _ _) (q_le_one _ _ _)

def PotS (κ : Fin L → K3 c0) (m : ℕ) : ℝ :=
  Pot (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)

lemma PotS_mono (κ : Fin L → K3 c0) {m m' : ℕ} (h : m ≤ m') :
    PotS c0 i ω κ m ≤ PotS c0 i ω κ m' := Pot_anti _ _ (Sset_anti c0 i ω κ h)

lemma dpar_pos : 1 ≤ dpar c0 i ω := le_max_left _ _

lemma Xs_step (hU : 3 ≤ (Uset c0).card) (κ : Fin L → K3 c0) {s : Fin L} (hsi : s ≠ i)
    (ho : isOrd c0 (ω s).1) :
    Xs c0 i ω κ s.1 ≤ Real.sqrt (dpar c0 i ω) *
      (3 * (cavg s (fun κ => PotS c0 i ω κ (s.1 + 1)) κ - PotS c0 i ω κ s.1)
        + (dpar c0 i ω : ℝ) / ((Uset c0).card : ℝ) ^ 3) := by
  have h := potential_drift (Uset c0) hU (dpar c0 i ω) (dpar_pos c0 i ω) (Sset c0 i ω κ s.1)
  have e : cavg s (fun κ => PotS c0 i ω κ (s.1 + 1)) κ
      = Qop (Uset c0) 3 (Pot (Uset c0) (dpar c0 i ω)) (Sset c0 i ω κ s.1) := by
    unfold cavg Qop PotS
    congr 1; funext a
    show Pot (Uset c0) (dpar c0 i ω) (Sset c0 i ω (Function.update κ s a) (s.1 + 1)) = _
    rw [Sset_step c0 i ω κ hsi ho a]
  rw [e]
  unfold Xs PotS
  exact h

/-- Occupation estimate (Lemma 4.1), in weighted form: `g` plays the role of an arbitrary
nonnegative function measurable with respect to the ordinary contents before time `m`. -/
theorem occupation (hU : 3 ≤ (Uset c0).card) (hL : (L : ℝ) ≤ 3 * ((Uset c0).card : ℝ) ^ 3)
    (g : (Fin L → K3 c0) → ℝ) (hg0 : ∀ κ, 0 ≤ g κ) (m : ℕ)
    (hg : ∀ s : Fin L, m ≤ s.1 → IndepC g s) :
    avg (fun κ => g κ * ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), Xs c0 i ω κ s.1)
      ≤ 8 * pw (dpar c0 i ω) * avg g := by
  set d : ℝ := (dpar c0 i ω : ℝ) with hd
  set u : ℝ := ((Uset c0).card : ℝ) with hu
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast dpar_pos c0 i ω
  have hu3 : 3 ≤ u := by rw [hu]; exact_mod_cast hU
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd1
  set a : ℕ → ℝ := fun t => avg (fun κ => g κ * PotS c0 i ω κ t) with ha
  have hG : 0 ≤ avg g := avg_nonneg hg0
  have a_mono : ∀ t, a t ≤ a (t + 1) := fun t => avg_mono fun κ =>
    mul_le_mul_of_nonneg_left (PotS_mono c0 i ω κ (Nat.le_succ t)) (hg0 κ)
  have a_nonneg : ∀ t, 0 ≤ a t := fun t => avg_nonneg fun κ =>
    mul_nonneg (hg0 κ) (Pot_nonneg _ _ _)
  have a_le : ∀ t, a t ≤ d * avg g := by
    intro t
    rw [← avg_const_mul]
    exact avg_mono fun κ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Pot_le _ _ _) (hg0 κ)
  set good : Fin L → Prop := fun s => s ≠ i ∧ isOrd c0 (ω s).1 with hgood
  have step_good : ∀ s : Fin L, m ≤ s.1 → good s →
      avg (fun κ => g κ * Xs c0 i ω κ s.1)
        ≤ Real.sqrt d * 3 * (a (s.1 + 1) - a s.1) + Real.sqrt d * (d / u ^ 3) * avg g := by
    intro s hs hgs
    have h1 : avg (fun κ => g κ * Xs c0 i ω κ s.1)
        ≤ avg (fun κ => g κ * (Real.sqrt d *
          (3 * (cavg s (fun κ => PotS c0 i ω κ (s.1 + 1)) κ - PotS c0 i ω κ s.1) + d / u ^ 3))) :=
      avg_mono fun κ => mul_le_mul_of_nonneg_left (Xs_step c0 i ω hU κ hgs.1 hgs.2) (hg0 κ)
    have h2 : (fun κ => g κ * (Real.sqrt d *
          (3 * (cavg s (fun κ => PotS c0 i ω κ (s.1 + 1)) κ - PotS c0 i ω κ s.1) + d / u ^ 3)))
        = fun κ => ((Real.sqrt d * 3) * (g κ * cavg s (fun κ => PotS c0 i ω κ (s.1 + 1)) κ)
            - (Real.sqrt d * 3) * (g κ * PotS c0 i ω κ s.1))
            + (Real.sqrt d * (d / u ^ 3)) * g κ := by
      funext κ; ring
    rw [h2, avg_add, avg_sub, avg_const_mul, avg_const_mul, avg_const_mul,
      avg_mul_cavg (hg s hs)] at h1
    calc avg (fun κ => g κ * Xs c0 i ω κ s.1)
        ≤ _ := h1
      _ = _ := by simp only [ha]; ring
  have step_bad : ∀ s : Fin L, avg (fun κ => g κ * Xs c0 i ω κ s.1) ≤ avg g :=
    fun s => avg_mono fun κ => by
      calc g κ * Xs c0 i ω κ s.1 ≤ g κ * 1 :=
            mul_le_mul_of_nonneg_left (Xs_le_one c0 i ω κ s.1) (hg0 κ)
        _ = g κ := mul_one _
  have hsum : avg (fun κ => g κ * ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), Xs c0 i ω κ s.1)
      = ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), avg (fun κ => g κ * Xs c0 i ω κ s.1) := by
    rw [← avg_sum]; congr 1; funext κ; rw [Finset.mul_sum]
  rw [hsum]
  set term : Fin L → ℝ := fun s => Real.sqrt d * 3 * (a (s.1 + 1) - a s.1)
      + Real.sqrt d * (d / u ^ 3) * avg g + (if good s then 0 else avg g) with hterm
  have t1 : ∀ s : Fin L, 0 ≤ Real.sqrt d * 3 * (a (s.1 + 1) - a s.1) := fun s =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (a_mono s.1))
  have t2 : 0 ≤ Real.sqrt d * (d / u ^ 3) * avg g := by positivity
  have hterm_nonneg : ∀ s, 0 ≤ term s := by
    intro s; simp only [hterm]
    have := t1 s
    split_ifs <;> linarith
  have hle : ∀ s ∈ univ.filter (fun s : Fin L => m ≤ s.1),
      avg (fun κ => g κ * Xs c0 i ω κ s.1) ≤ term s := by
    intro s hs
    rw [Finset.mem_filter] at hs
    simp only [hterm]
    by_cases hgs : good s
    · rw [if_pos hgs]; have := step_good s hs.2 hgs; linarith
    · rw [if_neg hgs]; have := step_bad s; have := t1 s; linarith
  have hbad : ((univ.filter (fun s : Fin L => ¬ good s)).card : ℝ) ≤ 2 * d := by
    have h1 : (univ.filter (fun s : Fin L => ¬ good s)).card ≤ Zc c0 i ω + 1 := by
      unfold Zc
      rw [← Finset.card_insert_of_notMem (a := i)
        (s := univ.filter (fun j : Fin L => j ≠ i ∧ ¬ isOrd c0 (ω j).1)) (by simp)]
      apply Finset.card_le_card
      intro s hs
      rw [Finset.mem_filter] at hs
      by_cases hsi : s = i
      · rw [hsi]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, ?_⟩)
        intro ho; exact hs.2 ⟨hsi, ho⟩
    have h2 : Zc c0 i ω + 1 ≤ 2 * dpar c0 i ω := by
      have := le_max_left 1 (Zc c0 i ω)
      have := le_max_right 1 (Zc c0 i ω)
      unfold dpar; omega
    rw [hd]; exact_mod_cast h1.trans h2
  have hw : 0 ≤ Real.sqrt d * d * avg g := by positivity
  calc ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), avg (fun κ => g κ * Xs c0 i ω κ s.1)
      ≤ ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), term s := Finset.sum_le_sum hle
    _ ≤ ∑ s : Fin L, term s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => hterm_nonneg s)
    _ = Real.sqrt d * 3 * (a L - a 0) + L * (Real.sqrt d * (d / u ^ 3) * avg g)
          + (univ.filter (fun s : Fin L => ¬ good s)).card * avg g := by
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun t => a (t + 1) - a t) L, Finset.sum_range_sub,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 8 * pw d * avg g := by
        rw [pw_eq (by linarith : (0 : ℝ) ≤ d)]
        have f1 : Real.sqrt d * 3 * (a L - a 0) ≤ 3 * (Real.sqrt d * d * avg g) := by
          have := mul_le_mul_of_nonneg_left
            (show a L - a 0 ≤ d * avg g by linarith [a_le L, a_nonneg 0])
            (show 0 ≤ Real.sqrt d * 3 by positivity)
          linarith
        have f2 : (L : ℝ) * (Real.sqrt d * (d / u ^ 3) * avg g)
            ≤ 3 * (Real.sqrt d * d * avg g) := by
          have hu3' : (0 : ℝ) < u ^ 3 := by positivity
          have e : (L : ℝ) * (Real.sqrt d * (d / u ^ 3) * avg g)
              = (L / u ^ 3) * (Real.sqrt d * d * avg g) := by field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu3').mpr hL) hw
        have f3 : ((univ.filter (fun s : Fin L => ¬ good s)).card : ℝ) * avg g
            ≤ 2 * (Real.sqrt d * d * avg g) := by
          have h1 := mul_le_mul_of_nonneg_right hbad hG
          have h2 := mul_nonneg (sub_nonneg.mpr hsd) (mul_nonneg (by linarith : (0 : ℝ) ≤ d) hG)
          nlinarith
        linarith

/-- Indicator of `A_m` (for `m > i`) in the resampled model. -/
def xind (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) (m : ℕ) : ℝ :=
  if (i.1 < m ∧ Aev c0 i (Fm c0 ω κ θ) m) then 1 else 0

lemma Dn_eq (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) :
    ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) = ∑ m : Fin L, xind c0 i ω κ θ m.1 := by
  simp only [Dn, xind, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]

lemma xind_nonneg (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) (m : ℕ) : 0 ≤ xind c0 i ω κ θ m := by
  unfold xind; split_ifs <;> norm_num

lemma xind_le_one (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) (m : ℕ) : xind c0 i ω κ θ m ≤ 1 := by
  unfold xind; split_ifs <;> norm_num

def Ys (e : ℕ) (κ : Fin L → K3 c0) (m : ℕ) : ℝ :=
  if Sset c0 i ω κ m = ∅ then 0
  else if q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m) = 0 then 0
  else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) ^ e
    / pw (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m))

lemma Ys_nonneg (e : ℕ) (κ : Fin L → K3 c0) (m : ℕ) : 0 ≤ Ys c0 i ω e κ m := by
  unfold Ys; split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact div_nonneg (pow_nonneg (q_nonneg _ _ _) _) (pw_nonneg (q_nonneg _ _ _))

lemma Ys_indep (e : ℕ) (m : ℕ) (s : Fin L) (hs : m ≤ s.1) :
    IndepC (fun κ => Ys c0 i ω e κ m) s := by
  intro κ a
  simp only [Ys, Sset_update_ge c0 i ω κ hs a]

lemma Xs_indep (m : ℕ) (s : Fin L) (hs : m ≤ s.1) :
    IndepC (fun κ => Xs c0 i ω κ m) s := by
  intro κ a
  simp only [Xs, Sset_update_ge c0 i ω κ hs a]

lemma Ys_three (κ : Fin L → K3 c0) (m : ℕ) : Ys c0 i ω 3 κ m = Xs c0 i ω κ m := by
  unfold Ys Xs
  by_cases hE : Sset c0 i ω κ m = ∅
  · simp only [if_pos hE]
  · simp only [if_neg hE]
    by_cases hp : q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m) = 0
    · rw [if_pos hp, hp, pw_zero]
    · rw [if_neg hp]
      have h0 := q_nonneg (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)
      have hpos : 0 < pw (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne h0 (Ne.symm hp)) _
      rw [div_eq_iff hpos.ne', pw_mul_self h0]

lemma Ys_two_le (κ : Fin L → K3 c0) (m : ℕ) : Ys c0 i ω 2 κ m ≤ 1 := by
  unfold Ys
  split_ifs with hE hp
  · norm_num
  · norm_num
  · have h0 := q_nonneg (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)
    have h1 := q_le_one (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)
    have hpos : 0 < pw (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) :=
      Real.rpow_pos_of_pos (lt_of_le_of_ne h0 (Ne.symm hp)) _
    rw [div_le_one hpos, pw_eq h0, sq]
    apply mul_le_mul_of_nonneg_left _ h0
    exact Real.le_sqrt_of_sq_le (by nlinarith)

def Os (κ : Fin L → K3 c0) (m : ℕ) : ℝ :=
  ∑ s ∈ univ.filter (fun s : Fin L => m ≤ s.1), Xs c0 i ω κ s.1

lemma Os_nonneg (κ : Fin L → K3 c0) (m : ℕ) : 0 ≤ Os c0 i ω κ m :=
  Finset.sum_nonneg fun s _ => Xs_nonneg c0 i ω κ s.1

lemma pair_bound (hc0 : IsCl Finset.univ 3 c0) [Nonempty (K2 c0)] (e : ℕ) (he : 1 ≤ e)
    (htest : ∀ (κ : Fin L → K3 c0) (m : ℕ),
      avg (fun θ : Fin L → K2 c0 => if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0)
        ≤ if Sset c0 i ω κ m = ∅ then 0
          else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) ^ e)
    (κ : Fin L → K3 c0) (m : Fin L) :
    avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 *
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1)
      ≤ Ys c0 i ω e κ m.1 * Os c0 i ω κ m.1 := by
  have hx_le : ∀ (θ : Fin L → K2 c0) (t : ℕ),
      xind c0 i ω κ θ t ≤ if Aev c0 i (Fm c0 ω κ θ) t then (1 : ℝ) else 0 := by
    intro θ t
    unfold xind
    by_cases hA : Aev c0 i (Fm c0 ω κ θ) t
    · rw [if_pos hA]; split_ifs <;> norm_num
    · rw [if_neg hA, if_neg (fun h => hA h.2)]
  have hx_S : ∀ (θ : Fin L → K2 c0) (t : ℕ),
      xind c0 i ω κ θ t ≤ if Sset c0 i ω κ t = ∅ then (0 : ℝ) else 1 := by
    intro θ t
    by_cases hE : Sset c0 i ω κ t = ∅
    · rw [if_pos hE]
      refine le_trans (hx_le θ t) (le_of_eq (if_neg fun hA => ?_))
      have := Aev_Sset_nonempty c0 i ω hc0 κ θ t hA
      rw [hE] at this; simp at this
    · rw [if_neg hE]; exact xind_le_one c0 i ω κ θ t
  have hO := Os_nonneg c0 i ω κ m.1
  have hxm : avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1)
      ≤ if Sset c0 i ω κ m.1 = ∅ then 0
        else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m.1)) ^ e :=
    (avg_mono fun θ => hx_le θ m.1).trans (htest κ m.1)
  by_cases hE : Sset c0 i ω κ m.1 = ∅
  · have hz : ∀ θ : Fin L → K2 c0, xind c0 i ω κ θ m.1 *
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1 ≤ 0 := by
      intro θ
      have h1 := hx_S θ m.1
      rw [if_pos hE] at h1
      have h2 := xind_nonneg c0 i ω κ θ m.1
      have : xind c0 i ω κ θ m.1 = 0 := le_antisymm h1 h2
      rw [this, zero_mul]
    calc _ ≤ (0 : ℝ) := avg_le_of_le le_rfl hz
      _ ≤ _ := mul_nonneg (Ys_nonneg c0 i ω e κ m.1) hO
  rw [if_neg hE] at hxm
  set p := q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m.1) with hp
  have hp0 : 0 ≤ p := q_nonneg _ _ _
  by_cases hpz : p = 0
  · have hsumL : ∀ θ : Fin L → K2 c0,
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1 ≤ (L : ℝ) := by
      intro θ
      calc _ ≤ ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), (1 : ℝ) :=
            Finset.sum_le_sum fun s _ => xind_le_one c0 i ω κ θ s.1
        _ ≤ (L : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have h1 : avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 *
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1)
        ≤ avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 * (L : ℝ)) :=
      avg_mono fun θ => mul_le_mul_of_nonneg_left (hsumL θ) (xind_nonneg c0 i ω κ θ m.1)
    rw [avg_mul_const] at h1
    rw [hpz, zero_pow (by omega)] at hxm
    have h2 : avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1) * (L : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hxm (Nat.cast_nonneg _)
    exact (h1.trans h2).trans (mul_nonneg (Ys_nonneg c0 i ω e κ m.1) hO)
  · have hppos : 0 < pw p := Real.rpow_pos_of_pos (lt_of_le_of_ne hp0 (Ne.symm hpz)) _
    have hY : Ys c0 i ω e κ m.1 = p ^ e / pw p := by
      unfold Ys; rw [if_neg hE, if_neg hpz]
    have hsum : ∀ θ : Fin L → K2 c0,
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1
          ≤ Os c0 i ω κ m.1 / pw p := by
      intro θ
      unfold Os
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro s hs
      rw [Finset.mem_filter] at hs
      refine le_trans (hx_S θ s.1) ?_
      by_cases hEs : Sset c0 i ω κ s.1 = ∅
      · rw [if_pos hEs]; exact div_nonneg (Xs_nonneg c0 i ω κ s.1) hppos.le
      · rw [if_neg hEs, one_le_div hppos]
        unfold Xs; rw [if_neg hEs]
        exact pw_mono hp0 (q_anti _ _ (Sset_anti c0 i ω κ hs.2))
    have h1 : avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 *
        ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1)
        ≤ avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 * (Os c0 i ω κ m.1 / pw p)) :=
      avg_mono fun θ => mul_le_mul_of_nonneg_left (hsum θ) (xind_nonneg c0 i ω κ θ m.1)
    rw [avg_mul_const] at h1
    have h2 := mul_le_mul_of_nonneg_right hxm (div_nonneg hO hppos.le)
    rw [hY]
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by ring

/-- Core of Proposition 4.3. -/
lemma model_core (hc0 : IsCl Finset.univ 3 c0) (hU : 3 ≤ (Uset c0).card)
    (hL : (L : ℝ) ≤ 3 * ((Uset c0).card : ℝ) ^ 3) [Nonempty (K2 c0)] (e : ℕ) (he : 1 ≤ e)
    (htest : ∀ (κ : Fin L → K3 c0) (m : ℕ),
      avg (fun θ : Fin L → K2 c0 => if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0)
        ≤ if Sset c0 i ω κ m = ∅ then 0
          else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) ^ e) :
    avg (fun κ : Fin L → K3 c0 => avg fun θ : Fin L → K2 c0 =>
        ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ^ 2)
      ≤ 16 * pw (dpar c0 i ω) * ∑ m : Fin L, avg (fun κ : Fin L → K3 c0 => Ys c0 i ω e κ m.1) := by
  have h1 : ∀ (κ : Fin L → K3 c0),
      avg (fun θ : Fin L → K2 c0 => ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ^ 2)
        ≤ 2 * ∑ m : Fin L, Ys c0 i ω e κ m.1 * Os c0 i ω κ m.1 := by
    intro κ
    calc avg (fun θ : Fin L → K2 c0 => ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ^ 2)
        ≤ avg (fun θ : Fin L → K2 c0 => 2 * ∑ m : Fin L, xind c0 i ω κ θ m.1 *
            ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1) := by
          apply avg_mono; intro θ
          rw [Dn_eq]
          exact sq_sum_le (fun m : Fin L => xind c0 i ω κ θ m.1)
            (fun m => xind_nonneg c0 i ω κ θ m.1)
      _ = 2 * ∑ m : Fin L, avg (fun θ : Fin L → K2 c0 => xind c0 i ω κ θ m.1 *
            ∑ s ∈ univ.filter (fun s : Fin L => m.1 ≤ s.1), xind c0 i ω κ θ s.1) := by
          rw [avg_const_mul, avg_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun m _ => pair_bound c0 i ω hc0 e he htest κ m
  calc avg (fun κ : Fin L → K3 c0 => avg fun θ : Fin L → K2 c0 =>
        ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ^ 2)
      ≤ avg (fun κ : Fin L → K3 c0 => 2 * ∑ m : Fin L, Ys c0 i ω e κ m.1 * Os c0 i ω κ m.1) :=
        avg_mono h1
    _ = 2 * ∑ m : Fin L, avg (fun κ : Fin L → K3 c0 => Ys c0 i ω e κ m.1 * Os c0 i ω κ m.1) := by
        rw [avg_const_mul, avg_sum]
    _ ≤ 2 * ∑ m : Fin L, (8 * pw (dpar c0 i ω) *
          avg (fun κ : Fin L → K3 c0 => Ys c0 i ω e κ m.1)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun m _ =>
          occupation c0 i ω hU hL (fun κ => Ys c0 i ω e κ m.1)
            (fun κ => Ys_nonneg c0 i ω e κ m.1) m.1 (fun s hs => Ys_indep c0 i ω e m.1 s hs)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Squared delay conditional on the exposure (Proposition 4.3). -/
theorem model_bound (hc0 : IsCl Finset.univ 3 c0) (hU : 3 ≤ (Uset c0).card)
    (hL : (L : ℝ) ≤ 3 * ((Uset c0).card : ℝ) ^ 3) :
    avg (fun κ : Fin L → K3 c0 => avg fun θ : Fin L → K2 c0 =>
        ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ^ 2)
      ≤ if Vc c0 i ω = 0 then 128 * (dpar c0 i ω : ℝ) ^ 3
        else if Vc c0 i ω = 1 then 16 * L * pw (dpar c0 i ω)
        else (L : ℝ) ^ 2 := by
  have : Nonempty (K2 c0) := Cl_nonempty (by omega)
  have : Nonempty (K3 c0) := Cl_nonempty hU
  have hav := card_avail c0 i ω hc0
  have hd0 : (0 : ℝ) ≤ (dpar c0 i ω : ℝ) := Nat.cast_nonneg _
  have htest : ∀ e : ℕ, e ≤ (avail c0 i ω).card → ∀ (κ : Fin L → K3 c0) (m : ℕ),
      avg (fun θ : Fin L → K2 c0 => if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0)
        ≤ if Sset c0 i ω κ m = ∅ then 0
          else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) ^ e := by
    intro e he κ m
    refine le_trans (test_bound c0 i ω hc0 κ m) ?_
    split_ifs
    · exact le_rfl
    · exact pow_le_pow_of_le_one (q_nonneg _ _ _) (q_le_one _ _ _) he
  by_cases hV0 : Vc c0 i ω = 0
  · rw [if_pos hV0]
    have h := model_core c0 i ω hc0 hU hL 3 (by norm_num) (htest 3 (by omega))
    have h2 : ∑ m : Fin L, avg (fun κ : Fin L → K3 c0 => Ys c0 i ω 3 κ m.1)
        ≤ 8 * pw (dpar c0 i ω) := by
      have := occupation c0 i ω hU hL (fun _ => 1) (fun _ => zero_le_one) 0
        (fun s _ κ a => rfl)
      rw [avg_const, mul_one] at this
      refine le_trans (le_of_eq ?_) this
      rw [← avg_sum]
      congr 1; funext κ
      rw [one_mul, Finset.filter_true_of_mem (fun s _ => Nat.zero_le _)]
      exact Finset.sum_congr rfl fun m _ => Ys_three c0 i ω κ m.1
    calc _ ≤ _ := h
      _ ≤ 16 * pw (dpar c0 i ω) * (8 * pw (dpar c0 i ω)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pw_nonneg hd0))
      _ = 128 * (dpar c0 i ω : ℝ) ^ 3 := by rw [← pw_mul_self hd0]; ring
  rw [if_neg hV0]
  by_cases hV1 : Vc c0 i ω = 1
  · rw [if_pos hV1]
    have h := model_core c0 i ω hc0 hU hL 2 (by norm_num) (htest 2 (by omega))
    have h2 : ∑ m : Fin L, avg (fun κ : Fin L → K3 c0 => Ys c0 i ω 2 κ m.1) ≤ (L : ℝ) := by
      calc _ ≤ ∑ m : Fin L, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => avg_le_of_le zero_le_one fun κ => Ys_two_le c0 i ω κ m.1
        _ = L := by simp
    calc _ ≤ _ := h
      _ ≤ 16 * pw (dpar c0 i ω) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (pw_nonneg hd0))
      _ = _ := by ring
  · rw [if_neg hV1]
    apply avg_le_of_le (by positivity)
    intro κ
    apply avg_le_of_le (by positivity)
    intro θ
    have : Dn c0 i (Fm c0 ω κ θ) ≤ L := by
      unfold Dn
      exact (Finset.card_le_univ _).trans (by simp)
    have h' : ((Dn c0 i (Fm c0 ω κ θ) : ℕ) : ℝ) ≤ L := by exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2

end model

end

end F235
