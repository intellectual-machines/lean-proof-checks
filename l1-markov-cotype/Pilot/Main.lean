import Pilot.Core
import Pilot.Cuts
import Pilot.Resolvent

/-!
Main theorem of "Metric Markov cotype two of ℓ₁" (OpenAI math repository, family 332):
statement, and proof assembled from
* `flat_lemma`      (manuscript Lemma 3.1)            -- proved in `Pilot.Flat`
* `stopped_bound`   (manuscript (5.6)+(5.7))          -- proved in `Pilot.Core`
* `cuts`            (manuscript Lemma 2.1)            -- proved in `Pilot.Cuts`
* `geom_le_cesaro`, `resolvent_comparison` (resolvent kernel + manuscript Lemma 4.1)
                                                      -- proved in `Pilot.Geom`, `Pilot.Resolvent`
-/
open Finset BigOperators

namespace Pilot

/-- Mendel–Naor metric Markov cotype two with constant `C` (manuscript Definition 1.1). -/
def HasMetricMarkovCotypeTwo (X : Type*) [PseudoMetricSpace X] (C : ℝ) : Prop :=
  ∀ (n t : ℕ), 0 < t → ∀ (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, 0 ≤ π i) → ∑ i, π i = 1 → (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) →
    (∀ i j, π i * A i j = π j * A j i) →
    ∀ x : Fin n → X, ∃ y : Fin n → X,
      ∑ i, π i * dist (x i) (y i) ^ 2 + t * ∑ i, ∑ j, π i * A i j * dist (y i) (y j) ^ 2
        ≤ C ^ 2 * ∑ i, ∑ j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j
            * dist (x i) (x j) ^ 2

lemma n1_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (u : ι → ℝ) : 0 ≤ n1 w u :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (abs_nonneg _)

lemma phi_mem {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) : 0 ≤ phi r ∧ phi r ≤ 1 := by
  obtain ⟨h0, h1⟩ := h
  unfold phi
  constructor
  · nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) h0]

/-- **Main theorem of the manuscript (Theorem 1.2): `N₂(ℓ₁) ≤ 12√21`.** -/
theorem l1_metric_markov_cotype_two : HasMetricMarkovCotypeTwo L1 (12 * Real.sqrt 21) := by
  intro n t ht π A hπ hπ1 hA hA1 hrev x
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hstat : ∀ j, ∑ i, π i * A i j = π j := by
    intro j
    calc ∑ i, π i * A i j = ∑ i, π j * A j i := Finset.sum_congr rfl fun i _ => hrev i j
      _ = π j := by rw [← Finset.mul_sum, hA1 j, mul_one]
  obtain ⟨ι, _, w, z, T, hw, hz, hTz, hdist, hT⟩ := cuts x
  obtain ⟨N, hN, hNM, hMN, hπN, hrow, hcomp⟩ := resolvent_comparison t ht π A hπ hA hA1 hstat
  set p : ℝ := 1 / (t + 1) with hp
  set q : ℝ := t / (t + 1) with hq
  have hp0 : 0 < p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by rw [hp, hq]; field_simp; ring
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hqp : q / p = t := by rw [hp, hq, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ ht1]
  -- the resolvent averages `h i = p ∑ⱼ N i j z j`
  set h : Fin n → ι → ℝ := fun i => ∑ j, (p * N i j) • z j with hh
  have hz01 : ∀ i b, 0 ≤ z i b ∧ z i b ≤ 1 := fun i b => by
    rcases hz i b with h0 | h1
    · rw [h0]; constructor <;> norm_num
    · rw [h1]; constructor <;> norm_num
  have hrow' : ∀ i, ∑ j, p * N i j = 1 := fun i => by
    rw [← Finset.mul_sum, hrow i, hp]; field_simp
  have hh01 : ∀ i b, 0 ≤ h i b ∧ h i b ≤ 1 := by
    intro i b
    simp only [hh, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hp0.le (hN i j)) (hz01 j b).1
    · calc ∑ j, p * N i j * z j b ≤ ∑ j, p * N i j * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hz01 j b).2 (mul_nonneg hp0.le (hN i j))
        _ = 1 := by simp only [mul_one]; exact hrow' i
  have hharm : ∀ i, h i = p • z i + q • ∑ j, A i j • h j := by
    intro i
    funext b
    simp only [hh, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
    have e : ∀ k, p * N i k * z k b
        = p * ((if i = k then (1:ℝ) else 0) * z k b) + ∑ j, q * (A i j * (p * N j k * z k b)) := by
      intro k
      rw [← hMN i k]
      simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub]
      rw [sub_add_eq_add_sub]
      symm
      rw [sub_eq_iff_eq_add]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [Finset.sum_comm]
  refine ⟨fun i => T (fun b => phi (h i b)), ?_⟩
  have hsb := stopped_bound w hw π A N p q hp0 hq0 hpq hπ hA hA1 hN hNM hπN z h hz hh01 hharm
  rw [hqp] at hsb
  -- transfer through the contraction `T`
  have hx : ∀ i, dist (x i) (T (fun b => phi (h i b)))
      ≤ n1 w (fun b => phi (z i b) - phi (h i b)) := by
    intro i
    have hzphi : (fun b => phi (z i b)) = z i := by
      funext b
      rcases hz i b with h0 | h1
      · rw [h0, phi_zero]
      · rw [h1, phi_one]
    have := hT (z i) (fun b => phi (h i b))
    rw [hTz i] at this
    have h2 : n1 w (z i - fun b => phi (h i b)) = n1 w (fun b => phi (z i b) - phi (h i b)) := by
      conv_lhs => rw [← hzphi]
      rfl
    rw [h2] at this
    exact this
  have hy : ∀ i j, dist (T (fun b => phi (h i b))) (T (fun b => phi (h j b)))
      ≤ n1 w (fun b => phi (h j b) - phi (h i b)) := by
    intro i j
    have := hT (fun b => phi (h i b)) (fun b => phi (h j b))
    have h2 : n1 w ((fun b => phi (h i b)) - fun b => phi (h j b))
        = n1 w (fun b => phi (h j b) - phi (h i b)) := by
      simp only [n1, Pi.sub_apply]
      exact Finset.sum_congr rfl fun b _ => by rw [abs_sub_comm]
    rw [h2] at this
    exact this
  have hgeo := hcomp L1 x
  have hC : (12 * Real.sqrt 21) ^ 2 = 3024 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hC]
  have hd : ∀ i j, (ip w (z j - z i) (z j - z i)) ^ 2 = dist (x j) (x i) ^ 2 := fun i j => by
    rw [hdist j i]
  simp only [hd] at hsb
  calc ∑ i, π i * dist (x i) (T fun b => phi (h i b)) ^ 2
        + t * ∑ i, ∑ j, π i * A i j * dist (T fun b => phi (h i b)) (T fun b => phi (h j b)) ^ 2
      ≤ ∑ i, π i * (n1 w (fun b => phi (z i b) - phi (h i b))) ^ 2
        + t * ∑ i, ∑ j, π i * A i j * (n1 w (fun b => phi (h j b) - phi (h i b))) ^ 2 := by
        gcongr with i _ i _ j _
        · exact hπ i
        · exact hx i
        · exact mul_nonneg (hπ i) (hA i j)
        · exact hy i j
    _ ≤ 108 * ∑ i, ∑ j, π i * (p * N i j) * dist (x j) (x i) ^ 2 := hsb
    _ ≤ 108 * (28 * ∑ i, ∑ j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j
              * dist (x i) (x j) ^ 2) := by
        gcongr
    _ = 3024 * _ := by ring

end Pilot

#print axioms Pilot.flat_lemma
#print axioms Pilot.stopped_bound
#print axioms Pilot.l1_metric_markov_cotype_two
