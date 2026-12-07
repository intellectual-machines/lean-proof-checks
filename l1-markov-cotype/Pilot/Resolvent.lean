import Pilot.Geom
import Pilot.Core

/-!
The resolvent kernel `N = ∑ₛ qˢ Aˢ` of a stationary stochastic matrix and manuscript Lemma 4.1.
-/
open Finset BigOperators

namespace Pilot

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Powers of a stochastic matrix with stationary vector `π` are stochastic and keep `π` stationary. -/
lemma pow_stoch (π : κ → ℝ) (A : Matrix κ κ ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i, ∑ j, A i j = 1) (hstat : ∀ j, ∑ i, π i * A i j = π j) (s : ℕ) :
    (∀ i j, 0 ≤ (A ^ s) i j) ∧ (∀ i, ∑ j, (A ^ s) i j = 1) ∧ (∀ j, ∑ i, π i * (A ^ s) i j = π j) := by
  induction s with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  | succ s ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (h0 i k) (hA k j)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hA1, mul_one, h1]
    · simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ i, π i * ((A ^ s) i k * A k j) = π k * A k j := fun k => by
        rw [← h2 k, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [this, hstat]

/-- endpoint cost after `s` steps of the stationary chain -/
noncomputable def Dcost {X : Type*} [PseudoMetricSpace X] (π : κ → ℝ) (A : Matrix κ κ ℝ)
    (x : κ → X) (s : ℕ) : ℝ := ∑ i, ∑ j, π i * (A ^ s) i j * dist (x i) (x j) ^ 2

lemma Dcost_sqrt_subadd {X : Type*} [PseudoMetricSpace X] (π : κ → ℝ) (A : Matrix κ κ ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hA : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i, ∑ j, A i j = 1) (hstat : ∀ j, ∑ i, π i * A i j = π j) (x : κ → X) (r s : ℕ) :
    Real.sqrt (Dcost π A x (r + s)) ≤ Real.sqrt (Dcost π A x r) + Real.sqrt (Dcost π A x s) := by
  obtain ⟨hP0, hP1, hP2⟩ := pow_stoch π A hA hA1 hstat r
  obtain ⟨hQ0, hQ1, hQ2⟩ := pow_stoch π A hA hA1 hstat s
  set P := A ^ r with hP
  set Q := A ^ s with hQ
  set d : κ → κ → ℝ := fun i j => dist (x i) (x j) with hd
  set W : κ × κ × κ → ℝ := fun b => π b.1 * P b.1 b.2.1 * Q b.2.1 b.2.2 with hW
  set u : κ × κ × κ → ℝ := fun b => d b.1 b.2.1 with hu
  set v : κ × κ × κ → ℝ := fun b => d b.2.1 b.2.2 with hv
  have hW0 : ∀ b, 0 ≤ W b := fun b => mul_nonneg (mul_nonneg (hπ _) (hP0 _ _)) (hQ0 _ _)
  have hDr0 : 0 ≤ Dcost π A x r := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ _) (hP0 _ _)) (sq_nonneg _)
  have hDs0 : 0 ≤ Dcost π A x s := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ _) (hQ0 _ _)) (sq_nonneg _)
  -- the two marginals
  have hB1 : ip W u u = Dcost π A x r := by
    simp only [ip, hW, hu, Fintype.sum_prod_type, Dcost]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have : ∑ j, π i * P i k * Q k j * (d i k * d i k) = π i * P i k * (d i k * d i k) * ∑ j, Q k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hQ1 k]; simp only [hd]; ring
  have hB2 : ip W v v = Dcost π A x s := by
    simp only [ip, hW, hv, Fintype.sum_prod_type, Dcost]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i, π i * P i k * Q k j * (d k j * d k j) = (∑ i, π i * P i k) * (Q k j * (d k j * d k j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hP2 k]; simp only [hd]; ring
  -- Cauchy–Schwarz for the cross term
  have hu0 : ∀ b, 0 ≤ u b := fun b => dist_nonneg
  have hv0 : ∀ b, 0 ≤ v b := fun b => dist_nonneg
  set C : ℝ := ∑ b, W b * (u b * v b) with hC
  have hCC : C ^ 2 ≤ Dcost π A x r * Dcost π A x s := by
    have := ip_sq_le W hW0 u v
    simp only [abs_of_nonneg (hu0 _), abs_of_nonneg (hv0 _)] at this
    rwa [hB1, hB2] at this
  have hCle : C ≤ Real.sqrt (Dcost π A x r) * Real.sqrt (Dcost π A x s) := by
    rw [← Real.sqrt_mul hDr0]
    exact (le_abs_self C).trans (Real.abs_le_sqrt hCC)
  -- expand `D (r+s)` and use the triangle inequality
  have hA' : Dcost π A x (r + s) ≤ ∑ b, W b * (u b + v b) ^ 2 := by
    simp only [Dcost, pow_add, Matrix.mul_apply, hW, hu, hv, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have htri : dist (x i) (x j) ^ 2 ≤ (d i k + d k j) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
    have hw : 0 ≤ π i * (P i k * Q k j) := mul_nonneg (hπ i) (mul_nonneg (hP0 i k) (hQ0 k j))
    calc π i * ((A ^ r) i k * (A ^ s) k j) * dist (x i) (x j) ^ 2
        ≤ π i * (P i k * Q k j) * (d i k + d k j) ^ 2 := mul_le_mul_of_nonneg_left htri hw
      _ = π i * P i k * Q k j * (d i k + d k j) ^ 2 := by ring
  have hexp : ∑ b, W b * (u b + v b) ^ 2 = ip W u u + 2 * C + ip W v v := by
    simp only [ip, hC, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, hB1, hB2] at hA'
  have hfin : Dcost π A x (r + s)
      ≤ (Real.sqrt (Dcost π A x r) + Real.sqrt (Dcost π A x s)) ^ 2 := by
    have e1 := Real.sq_sqrt hDr0
    have e2 := Real.sq_sqrt hDs0
    nlinarith
  calc Real.sqrt (Dcost π A x (r + s))
      ≤ Real.sqrt ((Real.sqrt (Dcost π A x r) + Real.sqrt (Dcost π A x s)) ^ 2) :=
        Real.sqrt_le_sqrt hfin
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Resolvent kernel `N = ∑ₛ qˢ Aˢ` with `q = t/(t+1)`, together with manuscript Lemma 4.1
(geometric endpoint cost ≤ 28 × Cesàro endpoint cost). -/
theorem resolvent_comparison (t : ℕ) (ht : 0 < t) (π : κ → ℝ)
    (A : Matrix κ κ ℝ) (hπ : ∀ i, 0 ≤ π i) (hA : ∀ i j, 0 ≤ A i j)
    (hA1 : ∀ i, ∑ j, A i j = 1) (hstat : ∀ j, ∑ i, π i * A i j = π j) :
    ∃ N : κ → κ → ℝ, (∀ i j, 0 ≤ N i j) ∧
      (∀ i k, N i k - (t / (t + 1) : ℝ) * ∑ j, N i j * A j k = if i = k then 1 else 0) ∧
      (∀ i k, N i k - (t / (t + 1) : ℝ) * ∑ j, A i j * N j k = if i = k then 1 else 0) ∧
      (∀ j, ∑ i, π i * N i j = π j / (1 / (t + 1) : ℝ)) ∧
      (∀ i, ∑ j, N i j = (t + 1 : ℝ)) ∧
      ∀ (X : Type) [PseudoMetricSpace X] (x : κ → X),
        ∑ i, ∑ j, π i * ((1 / (t + 1) : ℝ) * N i j) * dist (x j) (x i) ^ 2
          ≤ 28 * ∑ i, ∑ j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j
              * dist (x i) (x j) ^ 2 := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  set q : ℝ := t / (t + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  have h1q : (1 - q)⁻¹ = t + 1 := by
    have : 1 - q = 1 / (t + 1) := by rw [hq]; field_simp; ring
    rw [this, one_div, inv_inv]
  have hpow := pow_stoch π A hA hA1 hstat
  have hle1 : ∀ s i j, (A ^ s) i j ≤ 1 := fun s i j => by
    rw [← (hpow s).2.1 i]
    exact Finset.single_le_sum (f := fun j => (A ^ s) i j) (fun k _ => (hpow s).1 i k) (Finset.mem_univ j)
  have hgeo := summable_geometric_of_lt_one hq0 hq1
  have hsum : ∀ i j, Summable (fun s : ℕ => q ^ s * (A ^ s) i j) := fun i j =>
    Summable.of_nonneg_of_le (fun s => mul_nonneg (pow_nonneg hq0 s) ((hpow s).1 i j))
      (fun s => mul_le_of_le_one_right (pow_nonneg hq0 s) (hle1 s i j)) hgeo
  set N : κ → κ → ℝ := fun i j => ∑' s : ℕ, q ^ s * (A ^ s) i j with hN
  have hHas : ∀ i j, HasSum (fun s : ℕ => q ^ s * (A ^ s) i j) (N i j) := fun i j => (hsum i j).hasSum
  have hshift : ∀ i k, N i k = (if i = k then (1:ℝ) else 0) + ∑' s : ℕ, q ^ (s + 1) * (A ^ (s + 1)) i k := by
    intro i k
    simp only [hN]
    rw [(hsum i k).tsum_eq_zero_add]
    simp [Matrix.one_apply]
  refine ⟨N, fun i j => tsum_nonneg fun s => mul_nonneg (pow_nonneg hq0 s) ((hpow s).1 i j),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have h1 : HasSum (fun s : ℕ => q * ∑ j, q ^ s * (A ^ s) i j * A j k) (q * ∑ j, N i j * A j k) :=
      (hasSum_sum fun j _ => (hHas i j).mul_right (A j k)).mul_left q
    have h2 : (fun s : ℕ => q * ∑ j, q ^ s * (A ^ s) i j * A j k)
        = fun s : ℕ => q ^ (s + 1) * (A ^ (s + 1)) i k := by
      funext s
      rw [pow_succ A s, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    rw [hshift i k, h1.tsum_eq]; ring
  · intro i k
    have h1 : HasSum (fun s : ℕ => q * ∑ j, A i j * (q ^ s * (A ^ s) j k)) (q * ∑ j, A i j * N j k) :=
      (hasSum_sum fun j _ => (hHas j k).mul_left (A i j)).mul_left q
    have h2 : (fun s : ℕ => q * ∑ j, A i j * (q ^ s * (A ^ s) j k))
        = fun s : ℕ => q ^ (s + 1) * (A ^ (s + 1)) i k := by
      funext s
      rw [pow_succ' A s, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    rw [hshift i k, h1.tsum_eq]; ring
  · intro j
    have h1 : HasSum (fun s : ℕ => ∑ i, π i * (q ^ s * (A ^ s) i j)) (∑ i, π i * N i j) :=
      hasSum_sum fun i _ => (hHas i j).mul_left (π i)
    have h2 : (fun s : ℕ => ∑ i, π i * (q ^ s * (A ^ s) i j)) = fun s : ℕ => q ^ s * π j := by
      funext s
      rw [← (hpow s).2.2 j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    have h3 := (hasSum_geometric_of_lt_one hq0 hq1).mul_right (π j)
    rw [h1.unique h3, h1q, one_div, div_inv_eq_mul]; ring
  · intro i
    have h1 : HasSum (fun s : ℕ => ∑ j, q ^ s * (A ^ s) i j) (∑ j, N i j) :=
      hasSum_sum fun j _ => hHas i j
    have h2 : (fun s : ℕ => ∑ j, q ^ s * (A ^ s) i j) = fun s : ℕ => q ^ s := by
      funext s
      rw [← Finset.mul_sum, (hpow s).2.1 i, mul_one]
    rw [h2] at h1
    rw [h1.unique (hasSum_geometric_of_lt_one hq0 hq1), h1q]
  · intro X _ x
    have hD0 : Dcost π A x 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [pow_zero, Matrix.one_apply]
      split_ifs with h
      · subst h; simp
      · simp
    have hD : ∀ s, 0 ≤ Dcost π A x s := fun s =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hπ _) ((hpow s).1 _ _)) (sq_nonneg _)
    have hg := (geom_le_cesaro (Dcost π A x) hD0 hD
      (Dcost_sqrt_subadd π A hπ hA hA1 hstat x) t ht).2
    have hHasD : HasSum (fun s : ℕ => q ^ s * Dcost π A x s)
        (∑ i, ∑ j, π i * N i j * dist (x i) (x j) ^ 2) := by
      have h1 : HasSum (fun s : ℕ => ∑ i, ∑ j, π i * (q ^ s * (A ^ s) i j) * dist (x i) (x j) ^ 2)
          (∑ i, ∑ j, π i * N i j * dist (x i) (x j) ^ 2) :=
        hasSum_sum fun i _ => hasSum_sum fun j _ =>
          ((hHas i j).mul_left (π i)).mul_right (dist (x i) (x j) ^ 2)
      have h2 : (fun s : ℕ => ∑ i, ∑ j, π i * (q ^ s * (A ^ s) i j) * dist (x i) (x j) ^ 2)
          = fun s : ℕ => q ^ s * Dcost π A x s := by
        funext s
        simp only [Dcost, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [h2] at h1
    have hR : ∑ i, ∑ j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j * dist (x i) (x j) ^ 2
        = 1 / (t : ℝ) * ∑ s ∈ Finset.Icc 1 t, Dcost π A x s := by
      have e : ∀ i j, π i * ((1 / (t : ℝ)) • ∑ s ∈ Finset.Icc 1 t, A ^ s) i j * dist (x i) (x j) ^ 2
          = ∑ s ∈ Finset.Icc 1 t, 1 / (t : ℝ) * (π i * (A ^ s) i j * dist (x i) (x j) ^ 2) := by
        intro i j
        rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp only [e, Dcost, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    calc ∑ i, ∑ j, π i * ((1 / (t + 1) : ℝ) * N i j) * dist (x j) (x i) ^ 2
        = 1 / (t + 1) * ∑ i, ∑ j, π i * N i j * dist (x i) (x j) ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [dist_comm]; ring
      _ = 1 / (t + 1) * ∑' s : ℕ, q ^ s * Dcost π A x s := by rw [hHasD.tsum_eq]
      _ ≤ 28 * (1 / (t : ℝ) * ∑ s ∈ Finset.Icc 1 t, Dcost π A x s) := hg
      _ = _ := by rw [hR]

end Pilot
