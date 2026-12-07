import Mathlib

/-!
Abstract form of manuscript Lemma 4.1: a geometric average of a root-subadditive sequence is at
most 28 times its Cesàro average.
-/
open Finset BigOperators

namespace Pilot

lemma sum_Icc_one (f : ℕ → ℝ) (t : ℕ) : ∑ s ∈ Finset.Icc 1 t, f s = ∑ i ∈ Finset.range t, f (i + 1) := by
  induction t with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem geom_le_cesaro (D : ℕ → ℝ) (hD0 : D 0 = 0) (hD : ∀ s, 0 ≤ D s)
    (hsub : ∀ r s, Real.sqrt (D (r + s)) ≤ Real.sqrt (D r) + Real.sqrt (D s))
    (t : ℕ) (ht : 0 < t) :
    Summable (fun s : ℕ => (t / (t + 1) : ℝ) ^ s * D s) ∧
    (1 / (t + 1) : ℝ) * ∑' s : ℕ, (t / (t + 1) : ℝ) ^ s * D s
      ≤ 28 * ((1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, D s) := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set q : ℝ := t / (t + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have hqn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have h1q : 1 - q = 1 / (t + 1) := by rw [hq]; field_simp; ring
  set S : ℝ := ∑ i ∈ Finset.range t, D (i + 1) with hS
  rw [sum_Icc_one]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hD _
  have sq (a : ℕ) : Real.sqrt (D a) ^ 2 = D a := Real.sq_sqrt (hD a)
  -- block estimate
  have hmul : ∀ j : ℕ, Real.sqrt (D (t * j)) ≤ j * Real.sqrt (D t) := by
    intro j
    induction j with
    | zero => simp [hD0]
    | succ j ih =>
      have := hsub (t * j) t
      rw [Nat.mul_succ]; push_cast; linarith
  have hblock : ∀ j r : ℕ, D (t * j + r) ≤ 2 * (j : ℝ) ^ 2 * D t + 2 * D r := by
    intro j r
    have h1 := (hsub (t * j) r).trans (add_le_add (hmul j) le_rfl)
    have h0 := Real.sqrt_nonneg (D (t * j + r))
    have h2 : D (t * j + r) ≤ (j * Real.sqrt (D t) + Real.sqrt (D r)) ^ 2 := by
      rw [← sq (t * j + r)]; exact pow_le_pow_left₀ h0 h1 2
    nlinarith [sq t, sq r, sq_nonneg (j * Real.sqrt (D t) - Real.sqrt (D r))]
  have h2 : ∀ a b : ℕ, D (a + b) ≤ 2 * D a + 2 * D b := by
    intro a b
    have h1 := hsub a b
    have h0 := Real.sqrt_nonneg (D (a + b))
    have : D (a + b) ≤ (Real.sqrt (D a) + Real.sqrt (D b)) ^ 2 := by
      rw [← sq (a + b)]; exact pow_le_pow_left₀ h0 h1 2
    nlinarith [sq a, sq b, sq_nonneg (Real.sqrt (D a) - Real.sqrt (D b))]
  -- sums over `range (t+1)`
  have hR1 : ∑ r ∈ Finset.range (t + 1), D r = S := by
    rw [Finset.sum_range_succ', hD0, add_zero]
  have hR0 : ∑ r ∈ Finset.range t, D r ≤ S := by
    have := Finset.sum_range_succ D t
    rw [hR1] at this
    linarith [hD t]
  have hDt : (t + 1 : ℝ) * D t ≤ 4 * S := by
    have h : ∑ r ∈ Finset.range (t + 1), D t ≤ ∑ r ∈ Finset.range (t + 1), (2 * D r + 2 * D (t - r)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have := h2 r (t - r)
      rwa [Nat.add_sub_cancel' hr'] at this
    have hrefl : ∑ r ∈ Finset.range (t + 1), D (t - r) = ∑ r ∈ Finset.range (t + 1), D r := by
      have := Finset.sum_range_reflect D (t + 1)
      simpa using this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrefl, hR1] at h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  -- the periodic part
  set f : ℕ → ℝ := fun s => D (s % t) with hf
  have hfM : ∀ s, f s ≤ S := fun s => by
    have hm : s % t ∈ Finset.range t := Finset.mem_range.mpr (Nat.mod_lt _ ht)
    exact (Finset.single_le_sum (f := D) (fun i _ => hD i) hm).trans hR0
  have hgeo := summable_geometric_of_lt_one hq0 hq1
  have hsf : Summable (fun s : ℕ => q ^ s * f s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hq0 s) (hD _))
      (fun s => mul_le_mul_of_nonneg_left (hfM s) (pow_nonneg hq0 s)) (hgeo.mul_right S)
  set Sg : ℝ := ∑' s : ℕ, q ^ s * f s with hSg
  have hSg0 : 0 ≤ Sg := tsum_nonneg fun s => mul_nonneg (pow_nonneg hq0 s) (hD _)
  have hqt : q ^ t ≤ 1 / 2 := by
    have hb : (2 : ℝ) ≤ (1 + 1 / (t : ℝ)) ^ t := by
      have := one_add_mul_le_pow (a := 1 / (t : ℝ)) (by have : (0:ℝ) ≤ 1 / t := by positivity
                                                        linarith) t
      have e : (1 : ℝ) + t * (1 / t) = 2 := by field_simp; norm_num
      linarith
    have hqq : q = (1 + 1 / (t : ℝ))⁻¹ := by rw [hq]; field_simp
    rw [hqq, inv_pow]
    calc ((1 + 1 / (t : ℝ)) ^ t)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb
      _ = 1 / 2 := by norm_num
  have hSg2 : Sg ≤ 2 * S := by
    have hsplit := hsf.sum_add_tsum_nat_add t
    have hshift : ∑' i : ℕ, q ^ (i + t) * f (i + t) = q ^ t * Sg := by
      rw [hSg, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      simp only [hf, Nat.add_mod_right]; rw [pow_add]; ring
    have hfin : ∑ i ∈ Finset.range t, q ^ i * f i ≤ S := by
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) hR0
      have hi' := Finset.mem_range.mp hi
      simp only [hf, Nat.mod_eq_of_lt hi']
      exact mul_le_of_le_one_left (hD i) (pow_le_one₀ hq0 hq1.le)
    rw [hshift] at hsplit
    nlinarith
  -- main comparison of series
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hqn
  have hsqs : Summable (fun s : ℕ => ((s : ℝ) ^ 2 * q ^ s)) := hsq.summable
  set g : ℕ → ℝ := fun s => (2 * D t / (t : ℝ) ^ 2) * ((s : ℝ) ^ 2 * q ^ s) + 2 * (q ^ s * f s) with hg
  have hgs : Summable g := (hsqs.mul_left _).add (hsf.mul_left _)
  have hle : ∀ s : ℕ, q ^ s * D s ≤ g s := by
    intro s
    have hb := hblock (s / t) (s % t)
    rw [Nat.div_add_mod] at hb
    have hc : ((s / t : ℕ) : ℝ) ≤ (s : ℝ) / t := Nat.cast_div_le
    have hc2 : ((s / t : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    have hqs := pow_nonneg hq0 s
    have : D s ≤ 2 * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) * D t + 2 * f s := by
      have := mul_le_mul_of_nonneg_right hc2 (hD t)
      simp only [hf]; linarith
    calc q ^ s * D s ≤ q ^ s * (2 * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) * D t + 2 * f s) :=
          mul_le_mul_of_nonneg_left this hqs
      _ = g s := by simp only [hg]; ring
  have hsum : Summable (fun s : ℕ => q ^ s * D s) :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hq0 s) (hD s)) hle hgs
  refine ⟨hsum, ?_⟩
  have htsum : ∑' s : ℕ, q ^ s * D s ≤ (2 * D t / (t : ℝ) ^ 2) * (q * (1 + q) / (1 - q) ^ 3) + 2 * Sg := by
    refine (hsum.tsum_le_tsum hle hgs).trans_eq ?_
    rw [hg, (hsqs.mul_left _).tsum_add (hsf.mul_left _), tsum_mul_left, tsum_mul_left, hsq.tsum_eq]
  -- arithmetic
  have hp0 : (0 : ℝ) < 1 / (t + 1) := by positivity
  have e1 : (1 / (t + 1) : ℝ) * (q * (1 + q) / (1 - q) ^ 3) = t * (2 * t + 1) := by
    rw [h1q, hq]; field_simp; ring
  have hfirst : (1 / (t + 1) : ℝ) * ((2 * D t / (t : ℝ) ^ 2) * (q * (1 + q) / (1 - q) ^ 3))
      = D t * (2 * (2 * t + 1) / t) := by
    rw [mul_left_comm, e1]; field_simp
  have hk : (2 * (2 * (t:ℝ) + 1) / t) ≤ 6 := by
    rw [div_le_iff₀ htR]
    have : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hDt' : D t ≤ 4 * (1 / (t:ℝ) * S) := by
    rw [show 4 * (1 / (t:ℝ) * S) = 4 * S / t by field_simp, le_div_iff₀ htR]
    nlinarith [hD t]
  have hsec : (1 / (t + 1) : ℝ) * (2 * Sg) ≤ 4 * (1 / (t:ℝ) * S) := by
    have : (1 / (t + 1) : ℝ) * (2 * Sg) ≤ 1 / (t + 1) * (4 * S) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    refine this.trans ?_
    have : (1 / ((t:ℝ) + 1)) ≤ 1 / t := one_div_le_one_div_of_le htR (by linarith)
    nlinarith
  have hW0 : 0 ≤ 1 / (t:ℝ) * S := by positivity
  calc (1 / (t + 1) : ℝ) * ∑' s : ℕ, q ^ s * D s
      ≤ 1 / (t + 1) * ((2 * D t / (t : ℝ) ^ 2) * (q * (1 + q) / (1 - q) ^ 3) + 2 * Sg) :=
        mul_le_mul_of_nonneg_left htsum hp0.le
    _ = D t * (2 * (2 * t + 1) / t) + 1 / (t + 1) * (2 * Sg) := by rw [mul_add, hfirst]
    _ ≤ 28 * (1 / (t:ℝ) * S) := by
        have := mul_le_mul_of_nonneg_left hk (hD t)
        nlinarith

end Pilot
