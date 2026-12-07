/-
Family 084.  Section 2 of the paper: Proposition 2.1 (for every ratio) implies Theorem 1.1.

The paper indexes the dilations by `k ∈ ℤ` with budgets `p_k = (η/64) 4^{-|k|}` and bounds
`m(±2^k H_k ∩ [0,1]) ≤ max(1,2^k) ρ(H_k)` exactly.  Here the same idea is carried out with
four `ℕ`-indexed families of scales `±2^n, ±2^{-n}`, budgets `(η/480) 4^{-n}` and the cruder
bound `m({y : a y ∈ H} ∩ [0,1]) ≤ (2 + 3/|a|) ρ(H)`; only the constants differ.
-/
import F084.Defs

namespace F084

open MeasureTheory Set

section periodic

variable {H : Set ℝ}

lemma periodic_int (hper : ∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) (j : ℤ) (x : ℝ) :
    x + (j : ℝ) ∈ H ↔ x ∈ H := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : x + (((i : ℤ) + 1 : ℤ) : ℝ) = (x + ((i : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [e, hper]; exact ih
  | pred i ih =>
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(i : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← hper, e]; exact ih

lemma vol_unit (hper : ∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) (j : ℤ) :
    volume (H ∩ Ico (j : ℝ) (j + 1)) = volume (H ∩ Ico (0 : ℝ) 1) := by
  have h : (fun x : ℝ => x + (j : ℝ)) ⁻¹' (H ∩ Ico (j : ℝ) (j + 1)) = H ∩ Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ico, periodic_int hper j x]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  rw [← h]
  exact (measure_preimage_add_right volume (j : ℝ) _).symm

lemma vol_Ico_le (hper : ∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) (a : ℤ) (m : ℕ) :
    volume (H ∩ Ico (a : ℝ) (a + m)) ≤ m * volume (H ∩ Ico (0 : ℝ) 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : H ∩ Ico (a : ℝ) (a + ((m + 1 : ℕ) : ℝ)) ⊆
        (H ∩ Ico (a : ℝ) (a + m)) ∪
          (H ∩ Ico (((a + m : ℤ)) : ℝ) (((a + m : ℤ) : ℝ) + 1)) := by
      rintro x ⟨hx, h1, h2⟩
      push_cast at h2
      by_cases h : x < a + m
      · exact Or.inl ⟨hx, h1, h⟩
      · rw [not_lt] at h
        refine Or.inr ⟨hx, ?_, ?_⟩
        · push_cast; linarith
        · push_cast; linarith
    calc volume (H ∩ Ico (a : ℝ) (a + ((m + 1 : ℕ) : ℝ)))
        ≤ volume ((H ∩ Ico (a : ℝ) (a + m)) ∪
          (H ∩ Ico (((a + m : ℤ)) : ℝ) (((a + m : ℤ) : ℝ) + 1))) := measure_mono hsub
      _ ≤ volume (H ∩ Ico (a : ℝ) (a + m)) +
          volume (H ∩ Ico (((a + m : ℤ)) : ℝ) (((a + m : ℤ) : ℝ) + 1)) := measure_union_le _ _
      _ ≤ m * volume (H ∩ Ico (0 : ℝ) 1) + volume (H ∩ Ico (0 : ℝ) 1) := by
          rw [vol_unit hper]
          exact add_le_add ih le_rfl
      _ = ((m + 1 : ℕ) : ENNReal) * volume (H ∩ Ico (0 : ℝ) 1) := by
          push_cast; ring

lemma vol_Icc_le (hper : ∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) (L : ℝ) (hL : 0 ≤ L) :
    volume (H ∩ Icc (-L) L) ≤ ENNReal.ofReal (2 * L + 3) * volume (H ∩ Ico (0 : ℝ) 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈L⌉₊ := ⟨_, rfl⟩
  have hN1 : L ≤ N := by rw [hN]; exact Nat.le_ceil L
  have hN2 : (N : ℝ) < L + 1 := by rw [hN]; exact Nat.ceil_lt_add_one hL
  have hsub : H ∩ Icc (-L) L ⊆
      H ∩ Ico (((-(N : ℤ)) : ℤ) : ℝ) ((((-(N : ℤ)) : ℤ) : ℝ) + ((2 * N + 1 : ℕ) : ℝ)) := by
    rintro x ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hcast : ((2 * N + 1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (2 * L + 3) := by
    calc ((2 * N + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((2 * N + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (2 * L + 3) := ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  calc volume (H ∩ Icc (-L) L)
      ≤ volume (H ∩ Ico (((-(N : ℤ)) : ℤ) : ℝ)
          ((((-(N : ℤ)) : ℤ) : ℝ) + ((2 * N + 1 : ℕ) : ℝ))) := measure_mono hsub
    _ ≤ ((2 * N + 1 : ℕ) : ENNReal) * volume (H ∩ Ico (0 : ℝ) 1) := vol_Ico_le hper _ _
    _ ≤ ENNReal.ofReal (2 * L + 3) * volume (H ∩ Ico (0 : ℝ) 1) := mul_le_mul' hcast le_rfl

/-- Measure of a dilated (possibly reflected) copy of a periodic set inside `[0,1]`. -/
lemma vol_scaled_le (hper : ∀ x : ℝ, x + 1 ∈ H ↔ x ∈ H) (a : ℝ) (ha : a ≠ 0) :
    volume ({y : ℝ | a * y ∈ H} ∩ Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (2 + 3 * |a|⁻¹) * volume (H ∩ Ico (0 : ℝ) 1) := by
  have hsub : {y : ℝ | a * y ∈ H} ∩ Icc (0 : ℝ) 1 ⊆
      (fun y : ℝ => a * y) ⁻¹' (H ∩ Icc (-|a|) |a|) := by
    rintro y ⟨hy, h0, h1⟩
    refine ⟨hy, ?_⟩
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg a) h1
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hcancel : |a|⁻¹ * |a| = 1 := inv_mul_cancel₀ hpos.ne'
  calc volume ({y : ℝ | a * y ∈ H} ∩ Icc (0 : ℝ) 1)
      ≤ volume ((fun y : ℝ => a * y) ⁻¹' (H ∩ Icc (-|a|) |a|)) := measure_mono hsub
    _ = ENNReal.ofReal |a⁻¹| * volume (H ∩ Icc (-|a|) |a|) :=
        Real.volume_preimage_mul_left ha _
    _ ≤ ENNReal.ofReal |a⁻¹| *
          (ENNReal.ofReal (2 * |a| + 3) * volume (H ∩ Ico (0 : ℝ) 1)) :=
        mul_le_mul' le_rfl (vol_Icc_le hper _ (abs_nonneg a))
    _ = ENNReal.ofReal (2 + 3 * |a|⁻¹) * volume (H ∩ Ico (0 : ℝ) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv]
        congr 2
        linear_combination 2 * hcancel

end periodic

/-- Union over `n` of the copies `{y : a_n y ∈ H_n}` of the sets `H_n`. -/
def scaledUnion (H : ℕ → Set ℝ) (a : ℕ → ℝ) : Set ℝ := ⋃ n, {y : ℝ | a n * y ∈ H n}

lemma mem_scaledUnion {H : ℕ → Set ℝ} {a : ℕ → ℝ} {y : ℝ} :
    y ∈ scaledUnion H a ↔ ∃ n, a n * y ∈ H n := by
  simp [scaledUnion]

lemma isOpen_scaledUnion {H : ℕ → Set ℝ} (hHo : ∀ n, IsOpen (H n)) (a : ℕ → ℝ) :
    IsOpen (scaledUnion H a) :=
  isOpen_iUnion fun n => (hHo n).preimage (continuous_const.mul continuous_id)

lemma vol_scaledUnion_le {H : ℕ → Set ℝ} {η : ℝ} (hη0 : 0 < η)
    (hHper : ∀ n, ∀ x : ℝ, x + 1 ∈ H n ↔ x ∈ H n)
    (hHvol : ∀ n, volume (H n ∩ Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal (6 * (η / 480 * (1 / 4 : ℝ) ^ n)))
    (a : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (hb : ∀ n, |a n|⁻¹ ≤ 2 ^ n) :
    volume (scaledUnion H a ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (η / 16 * 2) := by
  have hterm : ∀ n, volume ({y : ℝ | a n * y ∈ H n} ∩ Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (η / 16 * (1 / 2 : ℝ) ^ n) := by
    intro n
    have h1 : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have h2 : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h3 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have e : (2 + 3 * (2 : ℝ) ^ n) * (6 * (η / 480 * (1 / 4 : ℝ) ^ n)) =
        η / 80 * (2 * (1 / 4 : ℝ) ^ n + 3 * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n)) := by ring
    calc volume ({y : ℝ | a n * y ∈ H n} ∩ Icc (0 : ℝ) 1)
        ≤ ENNReal.ofReal (2 + 3 * |a n|⁻¹) * volume (H n ∩ Ico (0 : ℝ) 1) :=
          vol_scaled_le (hHper n) (a n) (ha n)
      _ ≤ ENNReal.ofReal (2 + 3 * (2 : ℝ) ^ n) *
            ENNReal.ofReal (6 * (η / 480 * (1 / 4 : ℝ) ^ n)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [hb n])) (hHvol n)
      _ = ENNReal.ofReal ((2 + 3 * (2 : ℝ) ^ n) * (6 * (η / 480 * (1 / 4 : ℝ) ^ n))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (η / 16 * (1 / 2 : ℝ) ^ n) := by
          apply ENNReal.ofReal_le_ofReal
          rw [e, h1]
          nlinarith [mul_le_mul_of_nonneg_left h2 hη0.le]
  have hsum : ∑' n : ℕ, ENNReal.ofReal (η / 16 * (1 / 2 : ℝ) ^ n) =
      ENNReal.ofReal (η / 16 * 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  calc volume (scaledUnion H a ∩ Icc (0 : ℝ) 1)
      = volume (⋃ n, ({y : ℝ | a n * y ∈ H n} ∩ Icc (0 : ℝ) 1)) := by
        rw [scaledUnion, iUnion_inter]
    _ ≤ ∑' n, volume ({y : ℝ | a n * y ∈ H n} ∩ Icc (0 : ℝ) 1) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (η / 16 * (1 / 2 : ℝ) ^ n) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (η / 16 * 2) := hsum

/-- Every positive scale is, up to a factor `2^n` or `2^{-n}`, in `[1,2]`. -/
lemma scale_norm (s : ℝ) (hs : 0 < s) :
    ∃ n : ℕ, (1 ≤ ((2 : ℝ) ^ n)⁻¹ * s ∧ ((2 : ℝ) ^ n)⁻¹ * s ≤ 2) ∨
      (1 ≤ (2 : ℝ) ^ n * s ∧ (2 : ℝ) ^ n * s ≤ 2) := by
  by_cases h : 1 ≤ s
  · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near h (one_lt_two : (1 : ℝ) < 2)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine ⟨n, Or.inl ⟨?_, ?_⟩⟩
    · rw [inv_mul_eq_div, le_div_iff₀ hpos]; linarith
    · rw [inv_mul_eq_div, div_le_iff₀ hpos]; rw [pow_succ] at h2; linarith
  · rw [not_le] at h
    have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr h.le
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hinv (one_lt_two : (1 : ℝ) < 2)
    have hc : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
    have h1' : (2 : ℝ) ^ n * s ≤ s⁻¹ * s := mul_le_mul_of_nonneg_right h1 hs.le
    have h2' : s⁻¹ * s < (2 : ℝ) ^ (n + 1) * s := mul_lt_mul_of_pos_right h2 hs
    refine ⟨n + 1, Or.inr ⟨by linarith, ?_⟩⟩
    rw [pow_succ]; nlinarith

/-- **Section 2 of the paper**: Proposition 2.1 for every ratio implies Theorem 1.1. -/
theorem main_of_periodic (hP : ∀ q : ℝ, 0 < q → q < 1 → PeriodicHitting q) : MainTheorem := by
  intro q hq0 hq1 η hη0 hη1
  have hp : ∀ n : ℕ, 0 < η / 480 * (1 / 4 : ℝ) ^ n ∧ η / 480 * (1 / 4 : ℝ) ^ n < 1 := by
    intro n
    have h4 : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
    have h4' : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by positivity, by nlinarith⟩
  choose H hHo hHper hHvol hHhit using
    fun n : ℕ => hP q hq0 hq1 (η / 480 * (1 / 4 : ℝ) ^ n) (hp n).1 (hp n).2
  have hpow : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => by positivity
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  have hbig : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ n := fun n =>
    (inv_le_one_of_one_le₀ (hone n)).trans (hone n)
  -- the four families of scales
  have v1 := vol_scaledUnion_le hη0 hHper hHvol (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹)
    (fun n => inv_ne_zero (hpow n).ne')
    (fun n => by rw [abs_inv, inv_inv, abs_of_pos (hpow n)])
  have v2 := vol_scaledUnion_le hη0 hHper hHvol (fun n : ℕ => (2 : ℝ) ^ n)
    (fun n => (hpow n).ne')
    (fun n => by rw [abs_of_pos (hpow n)]; exact hbig n)
  have v3 := vol_scaledUnion_le hη0 hHper hHvol (fun n : ℕ => -((2 : ℝ) ^ n)⁻¹)
    (fun n => neg_ne_zero.mpr (inv_ne_zero (hpow n).ne'))
    (fun n => by rw [abs_neg, abs_inv, inv_inv, abs_of_pos (hpow n)])
  have v4 := vol_scaledUnion_le hη0 hHper hHvol (fun n : ℕ => -(2 : ℝ) ^ n)
    (fun n => neg_ne_zero.mpr (hpow n).ne')
    (fun n => by rw [abs_neg, abs_of_pos (hpow n)]; exact hbig n)
  obtain ⟨C, hC⟩ : ∃ C : Set ℝ, C =
      ((scaledUnion H (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) ∪ scaledUnion H (fun n : ℕ => (2 : ℝ) ^ n)) ∪
        scaledUnion H (fun n : ℕ => -((2 : ℝ) ^ n)⁻¹)) ∪
        scaledUnion H (fun n : ℕ => -(2 : ℝ) ^ n) := ⟨_, rfl⟩
  have s1 : scaledUnion H (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) ⊆ C := by
    rw [hC]; intro y hy; exact Or.inl (Or.inl (Or.inl hy))
  have s2 : scaledUnion H (fun n : ℕ => (2 : ℝ) ^ n) ⊆ C := by
    rw [hC]; intro y hy; exact Or.inl (Or.inl (Or.inr hy))
  have s3 : scaledUnion H (fun n : ℕ => -((2 : ℝ) ^ n)⁻¹) ⊆ C := by
    rw [hC]; intro y hy; exact Or.inl (Or.inr hy)
  have s4 : scaledUnion H (fun n : ℕ => -(2 : ℝ) ^ n) ⊆ C := by
    rw [hC]; intro y hy; exact Or.inr hy
  have hCo : IsOpen C := by
    rw [hC]
    exact (((isOpen_scaledUnion hHo _).union (isOpen_scaledUnion hHo _)).union
      (isOpen_scaledUnion hHo _)).union (isOpen_scaledUnion hHo _)
  have hCvol : volume (C ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (η / 2) := by
    have hsub : C ∩ Icc (0 : ℝ) 1 ⊆
        (((scaledUnion H (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) ∩ Icc (0 : ℝ) 1) ∪
          (scaledUnion H (fun n : ℕ => (2 : ℝ) ^ n) ∩ Icc (0 : ℝ) 1)) ∪
          (scaledUnion H (fun n : ℕ => -((2 : ℝ) ^ n)⁻¹) ∩ Icc (0 : ℝ) 1)) ∪
          (scaledUnion H (fun n : ℕ => -(2 : ℝ) ^ n) ∩ Icc (0 : ℝ) 1) := by
      rw [hC]
      rintro y ⟨((h | h) | h) | h, hI⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, hI⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hI⟩))
      · exact Or.inl (Or.inr ⟨h, hI⟩)
      · exact Or.inr ⟨h, hI⟩
    have hadd : ENNReal.ofReal (η / 16 * 2) + ENNReal.ofReal (η / 16 * 2) +
        ENNReal.ofReal (η / 16 * 2) + ENNReal.ofReal (η / 16 * 2) = ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    refine (measure_mono hsub).trans ?_
    refine ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans ?_
    rw [← hadd]
    exact add_le_add (add_le_add (add_le_add v1 v2) v3) v4
  refine ⟨Icc (0 : ℝ) 1 \ C, isCompact_Icc.diff hCo, sdiff_subset, ?_, ?_⟩
  · -- measure
    have hcover : Icc (0 : ℝ) 1 ⊆ (Icc (0 : ℝ) 1 \ C) ∪ (C ∩ Icc (0 : ℝ) 1) := by
      intro y hy
      by_cases hc : y ∈ C
      · exact Or.inr ⟨hc, hy⟩
      · exact Or.inl ⟨hy, hc⟩
    have h1 : ENNReal.ofReal (1 - 0) ≤
        volume (Icc (0 : ℝ) 1 \ C) + ENNReal.ofReal (η / 2) := by
      rw [← Real.volume_Icc]
      exact (measure_mono hcover).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl hCvol))
    by_contra hlt
    rw [not_lt] at hlt
    have h2 : ENNReal.ofReal (1 - 0) ≤ ENNReal.ofReal (1 - η / 2) := by
      calc ENNReal.ofReal (1 - 0)
          ≤ volume (Icc (0 : ℝ) 1 \ C) + ENNReal.ofReal (η / 2) := h1
        _ ≤ ENNReal.ofReal (1 - η) + ENNReal.ofReal (η / 2) := add_le_add hlt le_rfl
        _ = ENNReal.ofReal (1 - η / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1; ring
    rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h2
    linarith
  · -- every nontrivial affine copy leaves the set
    intro x s hs
    have key : ∀ (a : ℕ → ℝ) (n' : ℕ), 1 ≤ a n' * s → a n' * s ≤ 2 →
        scaledUnion H a ⊆ C → ∃ n : ℕ, 1 ≤ n ∧ x + s * q ^ n ∉ Icc (0 : ℝ) 1 \ C := by
      intro a n' h1 h2 hsub
      obtain ⟨n, hn, hmem⟩ := hHhit n' (a n' * x) (a n' * s) h1 h2
      refine ⟨n, hn, fun hE => hE.2 (hsub ?_)⟩
      rw [mem_scaledUnion]
      refine ⟨n', ?_⟩
      have e : a n' * (x + s * q ^ n) = a n' * x + a n' * s * q ^ n := by ring
      rw [e]; exact hmem
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · obtain ⟨n', h | h⟩ := scale_norm (-s) (by linarith)
      · refine key (fun n : ℕ => -((2 : ℝ) ^ n)⁻¹) n' ?_ ?_ s3
        · show (1 : ℝ) ≤ -((2 : ℝ) ^ n')⁻¹ * s
          rw [neg_mul, ← mul_neg]; exact h.1
        · show -((2 : ℝ) ^ n')⁻¹ * s ≤ 2
          rw [neg_mul, ← mul_neg]; exact h.2
      · refine key (fun n : ℕ => -(2 : ℝ) ^ n) n' ?_ ?_ s4
        · show (1 : ℝ) ≤ -(2 : ℝ) ^ n' * s
          rw [neg_mul, ← mul_neg]; exact h.1
        · show -(2 : ℝ) ^ n' * s ≤ 2
          rw [neg_mul, ← mul_neg]; exact h.2
    · obtain ⟨n', h | h⟩ := scale_norm s hpos
      · exact key (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) n' h.1 h.2 s1
      · exact key (fun n : ℕ => (2 : ℝ) ^ n) n' h.1 h.2 s2

end F084
