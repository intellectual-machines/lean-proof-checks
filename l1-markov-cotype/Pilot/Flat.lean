import Mathlib

/-!
Pilot formalisation, OpenAI family 332: "Metric Markov cotype two of ℓ₁".
This file: Lemma 3.1 (the "flat map" quartic potential estimate), stated and proved in full.
-/
open Finset BigOperators

namespace Pilot

/-- The cubic `φ(r) = 3r² - 2r³`. -/
def phi (r : ℝ) : ℝ := 3 * r ^ 2 - 2 * r ^ 3

variable {ι : Type*} [Fintype ι]

/-- weighted ℓ₁ norm -/
def n1 (w : ι → ℝ) (u : ι → ℝ) : ℝ := ∑ b, w b * |u b|
/-- weighted Hilbert inner product -/
def ip (w : ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ b, w b * (u b * v b)

/-- scalar step of Lemma 3.1 -/
lemma phi_increment {r r' d : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (hr' : 0 ≤ r' ∧ r' ≤ 1)
    (hd : d = 0 ∨ d = 1) :
    |phi r' - phi r| ≤ 6 * |r - d| * |r' - r| + 3 * (r' - r) ^ 2 := by
  have key : phi r' - phi r = (r' - r) * (3 * (r + r') - 2 * (r ^ 2 + r * r' + r' ^ 2)) := by
    unfold phi; ring
  set g := 3 * (r + r') - 2 * (r ^ 2 + r * r' + r' ^ 2) with hg
  obtain ⟨h0, h1⟩ := hr
  obtain ⟨h0', h1'⟩ := hr'
  have hg0 : 0 ≤ g := by nlinarith [mul_nonneg h0 h0', mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1')]
  have hgd : g ≤ 6 * |r - d| + 3 * |r' - r| := by
    rcases hd with rfl | rfl
    · have : |r - 0| = r := by rw [sub_zero, abs_of_nonneg h0]
      rw [this]
      have := le_abs_self (r' - r)
      nlinarith [mul_nonneg h0 h0', sq_nonneg r, sq_nonneg r']
    · have : |r - 1| = 1 - r := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
      rw [this]
      have := neg_abs_le (r' - r)
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1'), sq_nonneg (1 - r), sq_nonneg (1 - r')]
  rw [key, abs_mul, abs_of_nonneg hg0]
  have hd2 : (r' - r) ^ 2 = |r' - r| * |r' - r| := by rw [← sq_abs]; ring
  rw [hd2]
  nlinarith [abs_nonneg (r' - r), mul_le_mul_of_nonneg_left hgd (abs_nonneg (r' - r))]

lemma ip_sq_le (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (u v : ι → ℝ) :
    (∑ b, w b * (|u b| * |v b|)) ^ 2 ≤ ip w u u * ip w v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun b => Real.sqrt (w b) * |u b|) (fun b => Real.sqrt (w b) * |v b|)
  have e1 : ∀ b, Real.sqrt (w b) * |u b| * (Real.sqrt (w b) * |v b|) = w b * (|u b| * |v b|) := by
    intro b
    have := Real.mul_self_sqrt (hw b)
    calc _ = (Real.sqrt (w b) * Real.sqrt (w b)) * (|u b| * |v b|) := by ring
      _ = _ := by rw [this]
  have e2 : ∀ x : ι → ℝ, ∀ b, (Real.sqrt (w b) * |x b|) ^ 2 = w b * (x b * x b) := by
    intro x b
    rw [mul_pow, Real.sq_sqrt (hw b), sq_abs]; ring
  simp only [e1, e2] at h
  simpa [ip] using h

lemma ip_cs (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (u v : ι → ℝ) :
    (ip w u v) ^ 2 ≤ ip w u u * ip w v v := by
  refine le_trans ?_ (ip_sq_le w hw u v)
  rw [sq_le_sq]
  have h1 : |ip w u v| ≤ ∑ b, w b * (|u b| * |v b|) := by
    unfold ip
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hw b)]
  exact h1.trans (le_abs_self _)

/-- **Lemma 3.1 of the manuscript.** For `u, u' ∈ [0,1]^ι` and a binary vector `e`,
`‖Φ(u') - Φ(u)‖_{1,w}² ≤ 108 (F_e(u') - F_e(u) - 4 ‖a‖²_H ⟨a, δ⟩_H)` with `a = u - e`, `δ = u' - u`,
`F_e(u) = ‖u - e‖_H⁴`. -/
theorem flat_lemma (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (u u' e : ι → ℝ)
    (hu : ∀ b, 0 ≤ u b ∧ u b ≤ 1) (hu' : ∀ b, 0 ≤ u' b ∧ u' b ≤ 1)
    (he : ∀ b, e b = 0 ∨ e b = 1) :
    (n1 w (fun b => phi (u' b) - phi (u b))) ^ 2 ≤
      108 * ((ip w (u' - e) (u' - e)) ^ 2 - (ip w (u - e) (u - e)) ^ 2
        - 4 * ip w (u - e) (u - e) * ip w (u - e) (u' - u)) := by
  set A := ip w (u - e) (u - e) with hA
  set D := ip w (u' - u) (u' - u) with hD
  set c := ip w (u - e) (u' - u) with hc
  set S := ∑ b, w b * (|(u - e) b| * |(u' - u) b|) with hS
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (mul_self_nonneg _)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (mul_self_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ =>
    mul_nonneg (hw b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hSS : S ^ 2 ≤ A * D := ip_sq_le w hw _ _
  have hcc : c ^ 2 ≤ A * D := ip_cs w hw _ _
  have hexp : ip w (u' - e) (u' - e) = A + 2 * c + D := by
    simp only [hA, hD, hc, ip, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hn1 : n1 w (fun b => phi (u' b) - phi (u b)) ≤ 6 * S + 3 * D := by
    simp only [n1, hS, hD, ip, Pi.sub_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have := phi_increment (hu b) (hu' b) (he b)
    have := mul_le_mul_of_nonneg_left this (hw b)
    nlinarith
  have hn0 : 0 ≤ n1 w (fun b => phi (u' b) - phi (u b)) :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (abs_nonneg _)
  rw [hexp]
  have h2 : (n1 w (fun b => phi (u' b) - phi (u b))) ^ 2 ≤ (6 * S + 3 * D) ^ 2 :=
    pow_le_pow_left₀ hn0 hn1 2
  nlinarith [sq_nonneg (6 * S - 3 * D), sq_nonneg (2 * c + D), mul_nonneg hA0 hD0]

end Pilot
