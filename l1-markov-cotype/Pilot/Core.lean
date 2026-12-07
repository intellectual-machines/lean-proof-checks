import Pilot.Flat

/-!
Deterministic form of Section 5.1 of the manuscript (the stopped-walk martingale estimate):
inequality (5.6) combined with the jump identity (5.7), with the martingale replaced by the
resolvent kernel `N = ∑ₛ qˢ Aˢ`, characterised here by `N (1 - qA) = 1` and `π N = π / p`.
-/
open Finset BigOperators

namespace Pilot

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma phi_zero : phi 0 = 0 := by norm_num [phi]
lemma phi_one : phi 1 = 1 := by norm_num [phi]

lemma ip_add_right (w : ι → ℝ) (a u v : ι → ℝ) : ip w a (u + v) = ip w a u + ip w a v := by
  simp only [ip, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
lemma ip_smul_right (w : ι → ℝ) (a u : ι → ℝ) (c : ℝ) : ip w a (c • u) = c * ip w a u := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
lemma ip_sum_right {σ : Type*} (s : Finset σ) (w : ι → ℝ) (a : ι → ℝ) (u : σ → ι → ℝ) :
    ip w a (∑ k ∈ s, u k) = ∑ k ∈ s, ip w a (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ip_add_right, ih]
lemma ip_zero_right (w : ι → ℝ) (a : ι → ℝ) : ip w a 0 = 0 := by simp [ip]

/-- **Stopped-walk estimate** (manuscript eq. (5.6) + (5.7)), deterministic form. -/
theorem stopped_bound (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b)
    (π : κ → ℝ) (A N : κ → κ → ℝ) (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hπ : ∀ i, 0 ≤ π i) (hA : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1)
    (hN : ∀ i j, 0 ≤ N i j)
    (hNM : ∀ i k, N i k - q * ∑ j, N i j * A j k = if i = k then 1 else 0)
    (hπN : ∀ j, ∑ i, π i * N i j = π j / p)
    (z h : κ → ι → ℝ) (hz : ∀ i b, z i b = 0 ∨ z i b = 1)
    (hh : ∀ i b, 0 ≤ h i b ∧ h i b ≤ 1)
    (hharm : ∀ i, h i = p • z i + q • ∑ j, A i j • h j) :
    ∑ i, π i * (n1 w (fun b => phi (z i b) - phi (h i b))) ^ 2
      + q / p * ∑ i, ∑ j, π i * A i j * (n1 w (fun b => phi (h j b) - phi (h i b))) ^ 2
      ≤ 108 * ∑ i, ∑ j, π i * (p * N i j) * (ip w (z j - z i) (z j - z i)) ^ 2 := by
  set c : κ → ℝ := fun j => p * (n1 w (fun b => phi (z j b) - phi (h j b))) ^ 2
      + q * ∑ k, A j k * (n1 w (fun b => phi (h k b) - phi (h j b))) ^ 2 with hc
  set f : κ → κ → ℝ := fun i j => (ip w (h j - z i) (h j - z i)) ^ 2 with hf
  set g : κ → κ → ℝ := fun i j => (ip w (z j - z i) (z j - z i)) ^ 2 with hg
  have hz01 : ∀ i b, 0 ≤ z i b ∧ z i b ≤ 1 := fun i b => by
    rcases hz i b with h0 | h1
    · rw [h0]; constructor <;> norm_num
    · rw [h1]; constructor <;> norm_num
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j => sq_nonneg _
  -- step 1: the flat lemma along one transition out of state `j`, centred at `z i`
  have key1 : ∀ i j, c j ≤ 108 * (p * g i j + q * ∑ k, A j k * f i k - f i j) := by
    intro i j
    have e1 := flat_lemma w hw (h j) (z j) (z i) (hh j) (hz01 j) (hz i)
    have e2 : ∀ k, _ := fun k => flat_lemma w hw (h j) (h k) (z i) (hh j) (hh k) (hz i)
    -- the linear terms cancel by harmonicity
    have hlin : p * ip w (h j - z i) (z j - h j)
        + q * ∑ k, A j k * ip w (h j - z i) (h k - h j) = 0 := by
      have hv : p • (z j - h j) + q • ∑ k, A j k • (h k - h j) = 0 := by
        have h1 : ∑ k, A j k • (h k - h j) = ∑ k, A j k • h k - h j := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hA1 j, one_smul]
        have h2 : h j = p • z j + q • ∑ k, A j k • h k := hharm j
        have h3 : q = 1 - p := by linarith
        rw [h1, smul_sub, smul_sub]
        calc p • z j - p • h j + (q • ∑ k, A j k • h k - q • h j)
            = (p • z j + q • ∑ k, A j k • h k) - (p + q) • h j := by rw [add_smul]; abel
          _ = 0 := by rw [← h2, hpq, one_smul, sub_self]
      have := congrArg (ip w (h j - z i)) hv
      rw [ip_add_right, ip_smul_right, ip_smul_right, ip_sum_right, ip_zero_right] at this
      simpa [ip_smul_right] using this
    have e2' : ∑ k, A j k * (n1 w (fun b => phi (h k b) - phi (h j b))) ^ 2
        ≤ ∑ k, A j k * (108 * (f i k - f i j
            - 4 * ip w (h j - z i) (h j - z i) * ip w (h j - z i) (h k - h j))) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (e2 k) (hA j k)
    have e3 : ∑ k, A j k * (108 * (f i k - f i j
            - 4 * ip w (h j - z i) (h j - z i) * ip w (h j - z i) (h k - h j)))
        = 108 * (∑ k, A j k * f i k - f i j
            - 4 * ip w (h j - z i) (h j - z i) * ∑ k, A j k * ip w (h j - z i) (h k - h j)) := by
      have : ∑ k, A j k * f i j = f i j := by rw [← Finset.sum_mul, hA1 j, one_mul]
      rw [Finset.mul_sum (a := 4 * ip w (h j - z i) (h j - z i))]
      nth_rewrite 2 [← this]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e1' := mul_le_mul_of_nonneg_left e1 hp.le
    have e2'' := mul_le_mul_of_nonneg_left (e2'.trans_eq e3) hq
    have hq' : q = 1 - p := by linarith
    have hz0 : ip w (h j - z i) (h j - z i) * (p * ip w (h j - z i) (z j - h j)
        + q * ∑ k, A j k * ip w (h j - z i) (h k - h j)) = 0 := by rw [hlin, mul_zero]
    have hf1 : (p + q) * f i j = f i j := by rw [hpq, one_mul]
    simp only [hc, hf, hg]
    simp only [hf] at e1' e2'' hf1
    linarith [e1', e2'', hz0, hf1]
  -- step 2: sum against the kernel `N i ·`
  have key2 : ∀ i, ∑ j, N i j * c j ≤ 108 * (p * ∑ j, N i j * g i j) := by
    intro i
    have h1 : ∑ j, N i j * c j ≤ ∑ j, N i j * (108 * (p * g i j + q * ∑ k, A j k * f i k - f i j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key1 i j) (hN i j)
    have h2 : ∑ j, N i j * (q * ∑ k, A j k * f i k - f i j) = - f i i := by
      have hsw : ∑ j, N i j * (q * ∑ k, A j k * f i k) = ∑ k, (q * ∑ j, N i j * A j k) * f i k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsw, ← Finset.sum_sub_distrib]
      have : ∀ k, (q * ∑ j, N i j * A j k) * f i k - N i k * f i k
          = - ((if i = k then (1:ℝ) else 0) * f i k) := by
        intro k; rw [← hNM i k]; ring
      simp only [this, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have h3 : ∑ j, N i j * (108 * (p * g i j + q * ∑ k, A j k * f i k - f i j))
        = 108 * (p * ∑ j, N i j * g i j) + 108 * ∑ j, N i j * (q * ∑ k, A j k * f i k - f i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h2] at h1
    nlinarith [hf0 i i]
  -- step 3: sum against `π`
  have key3 : ∑ i, π i * ∑ j, N i j * c j = ∑ j, π j / p * c j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hπN j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key4 : ∑ j, π j / p * c j
      = ∑ i, π i * (n1 w (fun b => phi (z i b) - phi (h i b))) ^ 2
        + q / p * ∑ i, ∑ j, π i * A i j * (n1 w (fun b => phi (h j b) - phi (h i b))) ^ 2 := by
    have hp' : p ≠ 0 := hp.ne'
    have each : ∀ j, π j / p * c j = π j * (n1 w (fun b => phi (z j b) - phi (h j b))) ^ 2
        + q / p * ∑ k, π j * A j k * (n1 w (fun b => phi (h k b) - phi (h j b))) ^ 2 := by
      intro j
      simp only [hc, mul_add, Finset.mul_sum]
      congr 1
      · first | (field_simp; ring) | field_simp
      · exact Finset.sum_congr rfl fun k _ => by first | (field_simp; ring) | field_simp
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => each j
  rw [← key4, ← key3]
  calc ∑ i, π i * ∑ j, N i j * c j
      ≤ ∑ i, π i * (108 * (p * ∑ j, N i j * g i j)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key2 i) (hπ i)
    _ = 108 * ∑ i, ∑ j, π i * (p * N i j) * g i j := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Pilot
