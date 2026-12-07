import Influence.Defs

open Finset BigOperators

namespace Influence.Final

open Influence

theorem sig_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < sig p :=
  Real.sqrt_pos.mpr (mul_pos hp0 (by linarith))

theorem sig_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sig p ^ 2 = p * (1 - p) :=
  Real.sq_sqrt (mul_pos hp0 (by linarith)).le

theorem sig_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sig p ≤ 1 := by
  nlinarith [sig_pos hp0 hp1, sig_sq hp0 hp1, sq_nonneg (p - 1 / 2)]

/-- Fallback bound: `Var f ≤ I/4`, and `I ≥ 0`. -/
theorem base (hV : StmtVar) (hW : StmtWeighted) (J : Type) [Fintype J] [DecidableEq J]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Cube J → Bool) :
    0 ≤ totalInfluence p f ∧ variance p f ≤ totalInfluence p f / 4 := by
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hq4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hw := hW J p hp0 hp1 f
  have hI : 0 ≤ totalInfluence p f := by
    have h0 : 0 ≤ ∑ S : Finset J, (S.card : ℝ) * coef p (val f) S ^ 2 :=
      Finset.sum_nonneg (fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    rw [hw] at h0
    by_contra h
    push Not at h
    nlinarith [mul_pos hq (neg_pos.mpr h)]
  refine ⟨hI, ?_⟩
  rw [hV J p hp0 hp1 f]
  calc ∑ S ∈ (Finset.univ : Finset (Finset J)).filter (fun S => S.Nonempty),
          coef p (val f) S ^ 2
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset J)).filter (fun S => S.Nonempty),
          (S.card : ℝ) * coef p (val f) S ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        have h1 : (1 : ℝ) ≤ S.card := by
          exact_mod_cast (Finset.mem_filter.mp hS).2.card_pos
        nlinarith [sq_nonneg (coef p (val f) S)]
    _ ≤ ∑ S : Finset J, (S.card : ℝ) * coef p (val f) S ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = p * (1 - p) * totalInfluence p f := hw
    _ ≤ totalInfluence p f / 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq4) hI]

/-- Thresholds from `log^α x = o(x^s)`. -/
theorem exists_threshold (α c1 c2 : ℝ) (h1 : 0 < c1) (h2 : 0 < c2) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 0 ≤ x →
      Real.log x ^ α ≤ c1 * x ∧ Real.log x ^ α ≤ c2 * x ^ (1 / 4 : ℝ) := by
  have e1 := (isLittleO_log_rpow_rpow_atTop α (zero_lt_one' ℝ)).bound h1
  have e2 := (isLittleO_log_rpow_rpow_atTop α (by norm_num : (0 : ℝ) < 1 / 4)).bound h2
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (e1.and e2)
  refine ⟨X, fun x hx hx0 => ?_⟩
  have a : ‖Real.log x ^ α‖ ≤ c1 * ‖x ^ (1 : ℝ)‖ := (hX x hx).1
  have b : ‖Real.log x ^ α‖ ≤ c2 * ‖x ^ (1 / 4 : ℝ)‖ := (hX x hx).2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] at a b
  rw [Real.rpow_one] at a
  exact ⟨(le_abs_self _).trans a, (le_abs_self _).trans b⟩

set_option maxHeartbeats 800000 in
/-- The large-`n` regime. -/
theorem large (hV : StmtVar) (hW : StmtWeighted) (hC : StmtCaptured) (r n : ℕ) (hr : 3 ≤ r)
    (X : ℝ)
    (hX : ∀ x : ℝ, X ≤ x → 0 ≤ x →
      Real.log x ^ ((r : ℝ) / (r - 1)) ≤ 1 / (2 * r) * x ∧
      Real.log x ^ ((r : ℝ) / (r - 1)) ≤ ((3 : ℝ) ^ ((r : ℝ) / (r - 1)))⁻¹ * x ^ (1 / 4 : ℝ))
    (M : ℕ) (hMX : X ≤ M) (hMr : r + 1 ≤ M) (hn : M * M ≤ n)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (f : Cube (Edge n r) → Bool) (hf : IsProperty f) :
    variance p f ≤ (2 * r + (192 * (r : ℝ)) ^ ((r : ℝ) / (r - 1)))
      / Real.log n ^ ((r : ℝ) / (r - 1)) * totalInfluence p f := by
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hr0 : (r : ℝ) ≠ 0 := hrpos.ne'
  set m := Nat.sqrt n with hm
  have hMm : M ≤ m := Nat.le_sqrt.mpr hn
  have hrm : r + 1 ≤ m := hMr.trans hMm
  have hmn : m ≤ n := Nat.sqrt_le_self n
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hmX : X ≤ m := hMX.trans (by exact_mod_cast hMm)
  have hmm : (m : ℝ) * m ≤ n := by
    exact_mod_cast (Nat.le_sqrt.mp (le_refl (Nat.sqrt n)))
  have hnlt : (n : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 1) := by
    exact_mod_cast (Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt n)))
  have hn16 : (16 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := hC n r m hr hrm hmn p hp0 hp1 f hf
  have hw := hW _ p hp0 hp1 f
  obtain ⟨hI, -⟩ := base hV hW _ p hp0 hp1 f
  rw [hV _ p hp0 hp1 f]
  obtain ⟨hE1, hE2⟩ := hX m hmX hm0
  have hσ0 := sig_pos hp0 hp1
  have hσ2 := sig_sq hp0 hp1
  have hσ1 := sig_le_one hp0 hp1
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hℓ0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hLn : Real.log n ≤ 3 * Real.log m := by
    have h : (n : ℝ) ≤ (m : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm4) (mul_nonneg hm0 hm0),
        mul_nonneg (sub_nonneg.mpr hm4) hm0]
    calc Real.log n ≤ Real.log ((m : ℝ) ^ 3) := Real.log_le_log hn0 h
      _ = 3 * Real.log m := by rw [Real.log_pow]; norm_num
  have hLn0 : 0 < Real.log n := Real.log_pos (by linarith)
  set α : ℝ := (r : ℝ) / ((r : ℝ) - 1) with hα
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα2 : α ≤ 2 := by rw [hα, div_le_iff₀ (by linarith)]; linarith
  have h3α : 0 < (3 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  set ℓ := Real.log (m : ℝ) with hℓ
  set σ := sig p with hσ
  set L := (σ * ℓ / 64 / r) ^ α with hL
  set A := Real.log (n : ℝ) ^ α with hAdef
  set D := (192 * (r : ℝ)) ^ α with hD
  set I := totalInfluence p f with hIdef
  have hA0 : 0 < A := Real.rpow_pos_of_pos hLn0 _
  have hD0 : 0 < D := Real.rpow_pos_of_pos (by linarith) _
  have hbase0 : 0 ≤ σ * ℓ / 64 / r :=
    div_nonneg (div_nonneg (mul_nonneg hσ0.le hℓ0) (by norm_num)) hrpos.le
  have hbase1 : σ * ℓ / 64 / r ≤ ℓ := by
    rw [div_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hℓ0 (sub_nonneg.mpr hσ1), mul_nonneg hℓ0 (sub_nonneg.mpr hr3)]
  have hLle : L ≤ ℓ ^ α := Real.rpow_le_rpow hbase0 hbase1 hα0.le
  have hcond : (r : ℝ) * L * ((m : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (r : ℝ) * L ≤ m / 2 := by
      have h2 : (r : ℝ) * ℓ ^ α ≤ r * (1 / (2 * r) * m) :=
        mul_le_mul_of_nonneg_left hE1 hrpos.le
      have e : (r : ℝ) * (1 / (2 * r) * m) = m / 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hLle hrpos.le]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)]
  have hlow := hc hcond
  have hAm : A ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc A ≤ (3 * ℓ) ^ α := Real.rpow_le_rpow hLn0.le hLn hα0.le
      _ = (3 : ℝ) ^ α * ℓ ^ α := Real.mul_rpow (by norm_num) hℓ0
      _ ≤ (3 : ℝ) ^ α * (((3 : ℝ) ^ α)⁻¹ * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hE2 h3α.le
      _ = (m : ℝ) ^ (1 / 4 : ℝ) := by rw [← mul_assoc, mul_inv_cancel₀ h3α.ne', one_mul]
  have hminv : (m : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / A := by
    calc (m : ℝ) ^ (-(1 / 4) : ℝ) = ((m : ℝ) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hm0 _
      _ ≤ A⁻¹ := inv_anti₀ hA0 hAm
      _ = 1 / A := (one_div A).symm
  have hσα : p * (1 - p) ≤ σ ^ α := by
    have h := Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 hα2
    rwa [Real.rpow_two, hσ2] at h
  have hLlow : p * (1 - p) * (A / D) ≤ L := by
    have hb : σ * (Real.log n / (192 * r)) ≤ σ * ℓ / 64 / r := by
      have h1 : Real.log n / (192 * r) ≤ ℓ / (64 * r) := by
        rw [div_le_div_iff₀ (show (0 : ℝ) < 192 * r by linarith)
          (show (0 : ℝ) < 64 * r by linarith)]
        nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hLn)]
      calc σ * (Real.log n / (192 * r)) ≤ σ * (ℓ / (64 * r)) :=
            mul_le_mul_of_nonneg_left h1 hσ0.le
        _ = σ * ℓ / 64 / r := by ring
    calc p * (1 - p) * (A / D) ≤ σ ^ α * (A / D) :=
          mul_le_mul_of_nonneg_right hσα (div_pos hA0 hD0).le
      _ = (σ * (Real.log n / (192 * r))) ^ α := by
          rw [Real.mul_rpow hσ0.le (div_nonneg hLn0.le (by linarith)),
            Real.div_rpow hLn0.le (by linarith)]
      _ ≤ L := Real.rpow_le_rpow (mul_nonneg hσ0.le (div_nonneg hLn0.le (by linarith)))
          hb hα0.le
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hq (div_pos hA0 hD0)) hLlow
  have step : ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter (fun S => S.Nonempty),
        coef p (val f) S ^ 2
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ L), coef p (val f) S ^ 2
        + (∑ S : Finset (Edge n r), (S.card : ℝ) * coef p (val f) S ^ 2) / L := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have hc2 := sq_nonneg (coef p (val f) S)
    have hdiv : 0 ≤ (S.card : ℝ) * coef p (val f) S ^ 2 / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc2) hLpos.le
    by_cases hS : S.Nonempty
    · have h1 : 1 ≤ S.card := hS.card_pos
      by_cases hSL : (S.card : ℝ) ≤ L
      · rw [if_pos hS, if_pos ⟨h1, hSL⟩]
        linarith
      · rw [if_pos hS, if_neg (fun h => hSL h.2), zero_add, le_div_iff₀ hLpos]
        nlinarith [mul_nonneg (sub_nonneg.mpr (not_le.mp hSL).le) hc2]
    · rw [if_neg hS]
      split_ifs <;> linarith
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter (fun S => S.Nonempty),
        coef p (val f) S ^ 2
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Edge n r))).filter
          (fun S => 1 ≤ S.card ∧ (S.card : ℝ) ≤ L), coef p (val f) S ^ 2
        + (∑ S : Finset (Edge n r), (S.card : ℝ) * coef p (val f) S ^ 2) / L := step
    _ ≤ 2 * r * (m : ℝ) ^ (-(1 / 4) : ℝ) * I + p * (1 - p) * I / L := by
        rw [hw]; linarith [hlow]
    _ ≤ 2 * r * (1 / A) * I + D / A * I := by
        have h1 : 2 * r * (m : ℝ) ^ (-(1 / 4) : ℝ) * I ≤ 2 * r * (1 / A) * I :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminv (by linarith)) hI
        have h2 : p * (1 - p) * I / L ≤ D / A * I := by
          rw [div_le_iff₀ hLpos]
          calc p * (1 - p) * I = D / A * I * (p * (1 - p) * (A / D)) := by
                rw [show D / A * I * (p * (1 - p) * (A / D))
                    = p * (1 - p) * I * (D / A * (A / D)) by ring,
                  div_mul_div_comm, mul_comm D A, div_self (mul_pos hA0 hD0).ne', mul_one]
            _ ≤ D / A * I * L :=
                mul_le_mul_of_nonneg_left hLlow (mul_nonneg (div_pos hD0 hA0).le hI)
        linarith
    _ = (2 * r + D) / A * I := by ring

theorem main (hV : Influence.StmtVar) (hW : Influence.StmtWeighted)
    (hC : Influence.StmtCaptured) : Influence.MainTheorem := by
  unfold MainTheorem
  intro r hr
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hα0 : 0 < (r : ℝ) / ((r : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have h3α : 0 < (3 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨X, hX⟩ := exists_threshold ((r : ℝ) / ((r : ℝ) - 1)) (1 / (2 * r))
    ((3 : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)))⁻¹ (by positivity) (inv_pos.mpr h3α)
  obtain ⟨M0, hM0⟩ := exists_nat_ge X
  have hMX : X ≤ ((max M0 (r + 1) : ℕ) : ℝ) :=
    hM0.trans (by exact_mod_cast le_max_left M0 (r + 1))
  have hMr : r + 1 ≤ max M0 (r + 1) := le_max_right _ _
  generalize max M0 (r + 1) = M at hMX hMr
  refine ⟨max (2 * r + (192 * (r : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
    (Real.log ((M * M : ℕ) : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) / 4),
    fun n hn p hp0 hp1 f hf => ?_⟩
  obtain ⟨hI, hvar⟩ := base hV hW _ p hp0 hp1 f
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hr.trans hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hA : 0 < Real.log n ^ ((r : ℝ) / ((r : ℝ) - 1)) := Real.rpow_pos_of_pos hlogn _
  by_cases hnN : M * M ≤ n
  · refine (large hV hW hC r n hr X hX M hMX hMr hnN p hp0 hp1 f hf).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hA.le) hI
  · have hnM : (n : ℝ) ≤ ((M * M : ℕ) : ℝ) := by exact_mod_cast (not_le.mp hnN).le
    have hAB : Real.log n ^ ((r : ℝ) / ((r : ℝ) - 1))
        ≤ Real.log ((M * M : ℕ) : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) :=
      Real.rpow_le_rpow hlogn.le (Real.log_le_log (by linarith) hnM) hα0.le
    have hquarter : (1 : ℝ) / 4 ≤ max (2 * r + (192 * (r : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
        (Real.log ((M * M : ℕ) : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) / 4)
        / Real.log n ^ ((r : ℝ) / ((r : ℝ) - 1)) := by
      rw [le_div_iff₀ hA]
      have := le_max_right (2 * r + (192 * (r : ℝ)) ^ ((r : ℝ) / ((r : ℝ) - 1)))
        (Real.log ((M * M : ℕ) : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1)) / 4)
      linarith
    calc variance p f ≤ totalInfluence p f / 4 := hvar
      _ = 1 / 4 * totalInfluence p f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hquarter hI

end Influence.Final

#print axioms Influence.Final.main
