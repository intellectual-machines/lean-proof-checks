/-
Family 084: deterministic lemmas about periodic grid keys (Section 3 of the paper, and the
boundary count / constancy step of Section 5).

Everything here is deterministic; no probability is used.
-/
import F084.Interface

namespace F084

open MeasureTheory Set
open scoped ENNReal

/-! ## 1. Grid size -/

/-- The constant `c = 4 / (1 - q)`. -/
noncomputable def cq (q : ℝ) : ℝ := 4 / (1 - q)

/-- The grid size `N_b = 2 ^ ⌈log₂ (c q⁻ᵇ)⌉`. -/
noncomputable def gridN (q : ℝ) (b : ℕ) : ℕ := 2 ^ (Nat.clog 2 ⌈cq q * (q⁻¹) ^ b⌉₊)

theorem gridN_pos (q : ℝ) (b : ℕ) : 0 < gridN q b := by
  unfold gridN
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))

theorem gridN_eq_two_pow (q : ℝ) (b : ℕ) :
    gridN q b = 2 ^ (Nat.clog 2 ⌈cq q * (q⁻¹) ^ b⌉₊) := rfl

theorem cq_ge_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 4 ≤ cq q := by
  unfold cq
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem one_le_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : ℕ) : 1 ≤ (q⁻¹) ^ b :=
  one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)

theorem four_le_cq_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : ℕ) :
    4 ≤ cq q * (q⁻¹) ^ b := by
  have h1 := cq_ge_four hq0 hq1
  have h2 := one_le_inv_pow hq0 hq1 b
  calc (4 : ℝ) = 4 * 1 := by norm_num
    _ ≤ cq q * (q⁻¹) ^ b := mul_le_mul h1 h2 zero_le_one (by linarith)

theorem gridN_lower (q : ℝ) (b : ℕ) : cq q * (q⁻¹) ^ b ≤ (gridN q b : ℝ) := by
  have h1 : cq q * (q⁻¹) ^ b ≤ (⌈cq q * (q⁻¹) ^ b⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ⌈cq q * (q⁻¹) ^ b⌉₊ ≤ gridN q b := Nat.le_pow_clog (by norm_num) _
  have h3 : ((⌈cq q * (q⁻¹) ^ b⌉₊ : ℕ) : ℝ) ≤ (gridN q b : ℝ) := by exact_mod_cast h2
  exact h1.trans h3

theorem gridN_upper {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : ℕ) :
    (gridN q b : ℝ) < 2 * cq q * (q⁻¹) ^ b := by
  have hy := four_le_cq_mul hq0 hq1 b
  have hm4 : (4 : ℝ) ≤ (⌈cq q * (q⁻¹) ^ b⌉₊ : ℝ) := hy.trans (Nat.le_ceil _)
  have hm4' : 4 ≤ ⌈cq q * (q⁻¹) ^ b⌉₊ := by exact_mod_cast hm4
  have hm1 : 1 < ⌈cq q * (q⁻¹) ^ b⌉₊ := by omega
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 ⌈cq q * (q⁻¹) ^ b⌉₊ = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos (by norm_num) hm1).ne'
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm1
  rw [hc] at h1
  have h1' : 2 ^ c < ⌈cq q * (q⁻¹) ^ b⌉₊ := h1
  have h2 : ((2 ^ c : ℕ) : ℝ) < cq q * (q⁻¹) ^ b := Nat.lt_ceil.mp h1'
  have h3 : gridN q b = 2 * 2 ^ c := by
    unfold gridN
    rw [hc, pow_succ, mul_comm]
  rw [h3]
  push_cast
  push_cast at h2
  linarith

theorem gridN_mono {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b b' : ℕ} (h : b ≤ b') :
    gridN q b ∣ gridN q b' := by
  have hc : 0 ≤ cq q := by linarith [cq_ge_four hq0 hq1]
  have hle : cq q * (q⁻¹) ^ b ≤ cq q * (q⁻¹) ^ b' :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hq0).mpr hq1.le) h) hc
  unfold gridN
  exact pow_dvd_pow 2 (Nat.clog_mono_right 2 (Nat.ceil_le_ceil hle))

/-- `gridN` is monotone in the usual order as well. -/
theorem gridN_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b b' : ℕ} (h : b ≤ b') :
    gridN q b ≤ gridN q b' :=
  Nat.le_of_dvd (gridN_pos q b') (gridN_mono hq0 hq1 h)

/-! ## 2. Keys -/

/-- The cell of `z`: `N ⌊z⌋ + key N z ≤ N z < N ⌊z⌋ + key N z + 1`. -/
theorem key_spec (N : ℕ) (z : ℝ) :
    (N : ℝ) * (⌊z⌋ : ℝ) + (key N z : ℝ) ≤ N * z ∧
      (N : ℝ) * z < (N : ℝ) * (⌊z⌋ : ℝ) + (key N z : ℝ) + 1 := by
  have hnn : (0 : ℝ) ≤ N * Int.fract z := mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg z)
  have h1 : (key N z : ℝ) ≤ N * Int.fract z := Nat.floor_le hnn
  have h2 : (N : ℝ) * Int.fract z < (key N z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz : Int.fract z = z - (⌊z⌋ : ℝ) := rfl
  rw [hz] at h1 h2
  constructor <;> linarith

/-- If `N z` lies in `[N a + r, N a + r + 1)` with `a` an integer and `r < N`, the key is `r`. -/
theorem key_eq_of_cell {N : ℕ} (hN : 0 < N) (a : ℤ) (r : ℕ) (hr : r < N) {z : ℝ}
    (h1 : (N : ℝ) * (a : ℝ) + (r : ℝ) ≤ N * z) (h2 : (N : ℝ) * z < (N : ℝ) * (a : ℝ) + (r : ℝ) + 1) :
    key N z = r := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrR : (r : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hr
  have hfl : ⌊z⌋ = a := by
    rw [Int.floor_eq_iff]
    constructor
    · have h : (N : ℝ) * (a : ℝ) ≤ N * z := by linarith
      exact le_of_mul_le_mul_left h hNR
    · have h : (N : ℝ) * z < N * ((a : ℝ) + 1) := by linarith
      exact lt_of_mul_lt_mul_left h hNR.le
  have hf : Int.fract z = z - (a : ℝ) := by
    rw [← hfl]; rfl
  unfold key
  rw [Nat.floor_eq_iff (mul_nonneg hNR.le (Int.fract_nonneg z)), hf]
  constructor <;> linarith

/-- Two points in the same real cell `[j/N, (j+1)/N)` have the same key. -/
theorem key_eq_of_int_cell {N : ℕ} (hN : 0 < N) (j : ℤ) {z z' : ℝ}
    (h1 : (j : ℝ) ≤ N * z) (h2 : (N : ℝ) * z < (j : ℝ) + 1)
    (h1' : (j : ℝ) ≤ N * z') (h2' : (N : ℝ) * z' < (j : ℝ) + 1) :
    key N z = key N z' := by
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hNZ.ne')
  have hrN : r < N := by
    have h := Int.emod_lt_of_pos j hNZ
    rw [hr] at h
    exact_mod_cast h
  have hj : (N : ℤ) * (j / (N : ℤ)) + j % (N : ℤ) = j := Int.mul_ediv_add_emod j N
  rw [hr] at hj
  have hjR : (N : ℝ) * ((j / (N : ℤ) : ℤ) : ℝ) + (r : ℝ) = (j : ℝ) := by exact_mod_cast hj
  have e1 : key N z = r := key_eq_of_cell hN (j / (N : ℤ)) r hrN (by linarith) (by linarith)
  have e2 : key N z' = r := key_eq_of_cell hN (j / (N : ℤ)) r hrN (by linarith) (by linarith)
  rw [e1, e2]

theorem key_lt {N : ℕ} (hN : 0 < N) (z : ℝ) : key N z < N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold key
  rw [Nat.floor_lt (mul_nonneg hNR.le (Int.fract_nonneg z))]
  calc (N : ℝ) * Int.fract z < N * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one z) hNR
    _ = N := mul_one _

theorem key_add_one (N : ℕ) (z : ℝ) : key N (z + 1) = key N z := by
  unfold key
  rw [Int.fract_add_one]

theorem key_add_int (N : ℕ) (z : ℝ) (m : ℤ) : key N (z + m) = key N z := by
  unfold key
  rw [Int.fract_add_intCast]

/-- Nesting: a finer key determines every coarser key.
(The hypothesis is `0 < N'`; together with `N ∣ N'` it gives `0 < N`.) -/
theorem key_nest {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') (z : ℝ) :
    key N z = key N' z / (N' / N) := by
  obtain ⟨d, rfl⟩ := hd
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN')
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hN')
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  rw [Nat.mul_div_cancel_left d hN]
  obtain ⟨s1, s2⟩ := key_spec (N * d) z
  push_cast at s1 s2
  have hlt : key (N * d) z / d < N := (Nat.div_lt_iff_lt_mul hdpos).mpr (key_lt hN' z)
  have hA : key (N * d) z / d * d ≤ key (N * d) z := Nat.div_mul_le_self _ _
  have hB : key (N * d) z + 1 ≤ (key (N * d) z / d + 1) * d := by
    have h1 : d * (key (N * d) z / d) + key (N * d) z % d = key (N * d) z := Nat.div_add_mod _ _
    have h2 : key (N * d) z % d < d := Nat.mod_lt _ hdpos
    have h3 : (key (N * d) z / d + 1) * d = d * (key (N * d) z / d) + d := by ring
    omega
  have hA' : ((key (N * d) z / d : ℕ) : ℝ) * d ≤ (key (N * d) z : ℝ) := by exact_mod_cast hA
  have hB' : (key (N * d) z : ℝ) + 1 ≤ (((key (N * d) z / d : ℕ) : ℝ) + 1) * d := by
    exact_mod_cast hB
  refine key_eq_of_cell hN ⌊z⌋ (key (N * d) z / d) hlt ?_ ?_
  · have h : (d : ℝ) * ((N : ℝ) * (⌊z⌋ : ℝ) + ((key (N * d) z / d : ℕ) : ℝ)) ≤ d * (N * z) := by
      linarith
    exact le_of_mul_le_mul_left h hdR
  · have h : (d : ℝ) * ((N : ℝ) * z) <
        d * ((N : ℝ) * (⌊z⌋ : ℝ) + ((key (N * d) z / d : ℕ) : ℝ) + 1) := by
      linarith
    exact lt_of_mul_lt_mul_left h hdR.le

theorem key_eq_of_fine {N N' : ℕ} (hd : N ∣ N') (hN' : 0 < N') {z z' : ℝ}
    (h : key N' z = key N' z') : key N z = key N z' := by
  rw [key_nest hN' hd z, key_nest hN' hd z', h]

theorem key_eq_dist {N : ℕ} (hN : 0 < N) {z z' : ℝ} (h : key N z = key N z') :
    ∃ m : ℤ, |z - z' - (m : ℝ)| < 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨s1, s2⟩ := key_spec N z
  obtain ⟨s1', s2'⟩ := key_spec N z'
  have hk : (key N z : ℝ) = (key N z' : ℝ) := by rw [h]
  refine ⟨⌊z⌋ - ⌊z'⌋, ?_⟩
  push_cast
  rw [abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀ hNR]
    linarith
  · rw [lt_div_iff₀ hNR]
    linarith

theorem cellSet_periodic (N : ℕ) (b : ℕ → Bool) (z : ℝ) :
    z + 1 ∈ cellSet N b ↔ z ∈ cellSet N b := by
  show b (key N (z + 1)) = true ↔ b (key N z) = true
  rw [key_add_one]

theorem measurable_key (N : ℕ) : Measurable (key N) :=
  (measurable_fract.const_mul (N : ℝ)).nat_floor

theorem measurableSet_cellSet (N : ℕ) (b : ℕ → Bool) : MeasurableSet (cellSet N b) :=
  measurable_key N (MeasurableSet.of_discrete (s := {k : ℕ | b k = true}))

/-- Inside `[0,1)` the cell set is the union of the selected grid cells. -/
theorem cellSet_inter_Ico {N : ℕ} (hN : 0 < N) (b : ℕ → Bool) :
    cellSet N b ∩ Ico (0 : ℝ) 1 =
      ⋃ k ∈ (Finset.range N).filter (fun k => b k = true),
        Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext z
  simp only [mem_inter_iff, mem_iUnion, mem_Ico, Finset.mem_filter, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hz, h0, h1⟩
    have hfl : ⌊z⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
    obtain ⟨s1, s2⟩ := key_spec N z
    rw [hfl] at s1 s2
    simp only [Int.cast_zero, mul_zero, zero_add] at s1 s2
    refine ⟨key N z, ⟨key_lt hN z, hz⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hNR]; linarith
    · rw [lt_div_iff₀ hNR]; linarith
  · rintro ⟨k, ⟨hk, hbk⟩, h1, h2⟩
    rw [div_le_iff₀ hNR] at h1
    rw [lt_div_iff₀ hNR] at h2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    have hkey : key N z = k :=
      key_eq_of_cell hN 0 k hk (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨?_, ?_, ?_⟩
    · show b (key N z) = true
      rw [hkey]; exact hbk
    · have h : (0 : ℝ) * N ≤ z * N := by linarith
      exact le_of_mul_le_mul_right h hNR
    · have h : z * (N : ℝ) < 1 * N := by linarith
      exact lt_of_mul_lt_mul_right h hNR.le

theorem volume_cellSet {N : ℕ} (hN : 0 < N) (b : ℕ → Bool) :
    volume (cellSet N b ∩ Ico (0 : ℝ) 1) =
      ENNReal.ofReal
        ((((Finset.range N).filter (fun k => b k = true)).card : ℝ) / (N : ℝ)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.range N).filter (fun k => b k = true)) : Set ℕ)
      (fun k : ℕ => Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
    intro j hj k hk hjk
    refine Set.disjoint_left.mpr ?_
    intro z hzj hzk
    apply hjk
    have hj' : j < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
    have hk' : k < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
    simp only [mem_Ico] at hzj hzk
    rw [div_le_iff₀ hNR, lt_div_iff₀ hNR] at hzj hzk
    have e1 : key N z = j :=
      key_eq_of_cell hN 0 j hj' (by push_cast; linarith [hzj.1]) (by push_cast; linarith [hzj.2])
    have e2 : key N z = k :=
      key_eq_of_cell hN 0 k hk' (by push_cast; linarith [hzk.1]) (by push_cast; linarith [hzk.2])
    rw [← e1, e2]
  rw [cellSet_inter_Ico hN b, measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico)]
  have hk : ∀ k : ℕ, ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := fun k => by ring
  simp only [Real.volume_Ico, hk, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

/-! ## 3. No crossing -/

/-- If no point of `(1/N)ℤ` lies in `(x, x + δ]`, the key does not change. -/
theorem key_eq_of_no_grid_point {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ}
    (h : ∀ k : ℤ, ¬ (x < (k : ℝ) / N ∧ (k : ℝ) / N ≤ x + δ)) :
    key N (x + δ) = key N x := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have f1 : ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) ≤ N * x := Int.floor_le _
  have f2 : (N : ℝ) * x < ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x < ((⌊(N : ℝ) * x⌋ + 1 : ℤ) : ℝ) / N := by
    rw [lt_div_iff₀ hNR]; push_cast; linarith
  have hnot : ¬ (((⌊(N : ℝ) * x⌋ + 1 : ℤ) : ℝ) / N ≤ x + δ) := fun h' => h _ ⟨hx, h'⟩
  have hlt : x + δ < ((⌊(N : ℝ) * x⌋ + 1 : ℤ) : ℝ) / N := lt_of_not_ge hnot
  rw [lt_div_iff₀ hNR] at hlt
  push_cast at hlt
  have hδN : 0 ≤ δ * N := mul_nonneg hδ hNR.le
  exact key_eq_of_int_cell hN ⌊(N : ℝ) * x⌋ (by linarith) (by linarith) f1 f2

/-! ## 4. Stability density -/

/-- Centres `x` for which some point of `(1/N)ℤ` lies in `(x, x + δ]`. -/
def unstable (N : ℕ) (δ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x < (k : ℝ) / N ∧ (k : ℝ) / N ≤ x + δ}

theorem key_eq_of_not_mem_unstable {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) {x : ℝ}
    (h : x ∉ unstable N δ) : key N (x + δ) = key N x :=
  key_eq_of_no_grid_point hN hδ (fun k hk => h ⟨k, hk⟩)

theorem unstable_eq (N : ℕ) (δ : ℝ) :
    unstable N δ = ⋃ k : ℤ, Ico ((k : ℝ) / N - δ) ((k : ℝ) / N) := by
  ext x
  simp only [unstable, mem_setOf_eq, mem_iUnion, mem_Ico]
  constructor
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, by linarith, h1⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, h2, by linarith⟩

theorem measurableSet_unstable (N : ℕ) (δ : ℝ) : MeasurableSet (unstable N δ) := by
  rw [unstable_eq]
  exact MeasurableSet.iUnion (fun _ => measurableSet_Ico)

theorem unstable_periodic {N : ℕ} (hN : 0 < N) (δ x : ℝ) :
    x + 1 ∈ unstable N δ ↔ x ∈ unstable N δ := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  constructor
  · rintro ⟨k, h1, h2⟩
    have e : ((k - (N : ℤ) : ℤ) : ℝ) / N = (k : ℝ) / N - 1 := by
      push_cast
      rw [sub_div, div_self hN0]
    refine ⟨k - (N : ℤ), ?_, ?_⟩
    · rw [e]; linarith
    · rw [e]; linarith
  · rintro ⟨k, h1, h2⟩
    have e : ((k + (N : ℤ) : ℤ) : ℝ) / N = (k : ℝ) / N + 1 := by
      push_cast
      rw [add_div, div_self hN0]
    refine ⟨k + (N : ℤ), ?_, ?_⟩
    · rw [e]; linarith
    · rw [e]; linarith

theorem volume_unstable_le {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (unstable N δ ∩ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal ((N : ℝ) * δ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : unstable N δ ∩ Ico (0 : ℝ) 1 ⊆
      ⋃ m ∈ Finset.range N, Ico (((m : ℝ) + 1) / N - δ) (((m : ℝ) + 1) / N) := by
    rintro x ⟨⟨k, hk1, hk2⟩, hx0, hx1⟩
    have hnn : (0 : ℝ) ≤ N * x := mul_nonneg hNR.le hx0
    have hm1 : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ N * x := Nat.floor_le hnn
    have hm2 : (N : ℝ) * x < ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk1' : x * N < (k : ℝ) := (lt_div_iff₀ hNR).mp hk1
    have hk2' : (k : ℝ) ≤ (x + δ) * N := (div_le_iff₀ hNR).mp hk2
    have hmk : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℤ) < k := by
      have h : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast h
    have hmk' : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℤ) + 1 ≤ k := hmk
    have hmkR : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk'
    have hxN : (N : ℝ) * x < N * 1 := mul_lt_mul_of_pos_left hx1 hNR
    simp only [mem_iUnion, Finset.mem_range, mem_Ico, exists_prop]
    refine ⟨⌊(N : ℝ) * x⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt hnn]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hNR]; linarith
    · rw [lt_div_iff₀ hNR]; linarith
  calc volume (unstable N δ ∩ Ico (0 : ℝ) 1)
      ≤ volume (⋃ m ∈ Finset.range N, Ico (((m : ℝ) + 1) / N - δ) (((m : ℝ) + 1) / N)) :=
        measure_mono hsub
    _ ≤ ∑ m ∈ Finset.range N, volume (Ico (((m : ℝ) + 1) / N - δ) (((m : ℝ) + 1) / N)) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((N : ℝ) * δ) := by
        simp only [Real.volume_Ico, sub_sub_cancel, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-! ## 5. Separation within one window -/

/-- Points at real distance in `[1/N, 1/4]` have distinct keys (for `N ≥ 4`). -/
theorem key_ne_of_sep {N : ℕ} (hN4 : 4 ≤ N) {z z' : ℝ} (hlo : 1 / (N : ℝ) ≤ |z - z'|)
    (hhi : |z - z'| ≤ 1 / 4) : key N z ≠ key N z' := by
  intro h
  have hN : 0 < N := by omega
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have h14 : 1 / (N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hNR
  obtain ⟨m, hm⟩ := key_eq_dist hN h
  rw [abs_lt] at hm
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hz1, hz2⟩ := abs_le.mp hhi
  have m1 : (m : ℝ) < 1 := by linarith
  have m2 : (-1 : ℝ) < (m : ℝ) := by linarith
  have hm0 : m = 0 := by
    have a : m < 1 := by exact_mod_cast m1
    have b : -1 < m := by exact_mod_cast m2
    omega
  have hmR : (m : ℝ) = 0 := by exact_mod_cast hm0
  have hlt : |z - z'| < 1 / (N : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- If `c q⁻ᵇ ≤ N` then `N ≥ 4` and the cell width is at most `(1 - q) qᵇ / 4`. -/
theorem grid_fine {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b N : ℕ}
    (hN : cq q * (q⁻¹) ^ b ≤ (N : ℝ)) :
    4 ≤ N ∧ 1 / (N : ℝ) ≤ (1 - q) * q ^ b / 4 := by
  have h1q : (1 - q) ≠ 0 := by
    intro h0; linarith
  have hQpos : 0 < q ^ b := pow_pos hq0 b
  have hQ : q ^ b ≠ 0 := hQpos.ne'
  have hQ1 : q ^ b ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hpos : 0 < (1 - q) * q ^ b := mul_pos (by linarith) hQpos
  have hqQ : 0 < q * q ^ b := mul_pos hq0 hQpos
  have hc1 : (1 - q) * q ^ b ≤ 1 := by linarith
  have e : cq q * (q⁻¹) ^ b * ((1 - q) * q ^ b) = 4 := by
    unfold cq
    rw [inv_pow]
    have h : 4 / (1 - q) * (q ^ b)⁻¹ * ((1 - q) * q ^ b)
        = 4 * ((1 - q) / (1 - q)) * (q ^ b / q ^ b) := by ring
    rw [h, div_self h1q, div_self hQ]
    norm_num
  have hNQ : (4 : ℝ) ≤ N * ((1 - q) * q ^ b) :=
    calc (4 : ℝ) = cq q * (q⁻¹) ^ b * ((1 - q) * q ^ b) := e.symm
      _ ≤ N * ((1 - q) * q ^ b) := mul_le_mul_of_nonneg_right hN hpos.le
  have hN4R : (4 : ℝ) ≤ N :=
    hNQ.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) hc1)
  have hNR : (0 : ℝ) < N := by linarith
  refine ⟨by exact_mod_cast hN4R, ?_⟩
  rw [div_le_iff₀ hNR]
  linarith

/-- Powers of `q ∈ (0,1)` decrease. -/
theorem qpow_anti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m n : ℕ} (h : m ≤ n) : q ^ n ≤ q ^ m :=
  pow_le_pow_of_le_one hq0.le hq1.le h

theorem sep_center {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b N : ℕ}
    (ha : 2 * q ^ a ≤ 1 / 4) (hN : cq q * (q⁻¹) ^ b ≤ (N : ℝ)) (x : ℝ) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) {n : ℕ} (han : a ≤ n) (hnb : n ≤ b) :
    key N (x + t * q ^ n) ≠ key N x := by
  obtain ⟨hN4, hfine⟩ := grid_fine hq0 hq1 hN
  have hQb : 0 < q ^ b := pow_pos hq0 b
  have hqQ : 0 < q * q ^ b := mul_pos hq0 hQb
  have hn0 : 0 ≤ q ^ n := pow_nonneg hq0.le n
  have hbn : q ^ b ≤ q ^ n := qpow_anti hq0 hq1 hnb
  have hna : q ^ n ≤ q ^ a := qpow_anti hq0 hq1 han
  have hlo : q ^ b ≤ t * q ^ n :=
    calc q ^ b ≤ q ^ n := hbn
      _ = 1 * q ^ n := (one_mul _).symm
      _ ≤ t * q ^ n := mul_le_mul_of_nonneg_right ht1 hn0
  have hhi : t * q ^ n ≤ 2 * q ^ a := mul_le_mul ht2 hna hn0 (by norm_num)
  have e : x + t * q ^ n - x = t * q ^ n := by ring
  have hnn : 0 ≤ t * q ^ n := by linarith
  apply key_ne_of_sep hN4
  · rw [e, abs_of_nonneg hnn]; linarith
  · rw [e, abs_of_nonneg hnn]; linarith

theorem sep_pair {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b N : ℕ}
    (ha : 2 * q ^ a ≤ 1 / 4) (hN : cq q * (q⁻¹) ^ b ≤ (N : ℝ)) (x : ℝ) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) {n n' : ℕ} (han : a ≤ n) (hnn' : n < n') (hn'b : n' ≤ b) :
    key N (x + t * q ^ n) ≠ key N (x + t * q ^ n') := by
  obtain ⟨hN4, hfine⟩ := grid_fine hq0 hq1 hN
  have hQb : 0 < q ^ b := pow_pos hq0 b
  have hn0 : 0 ≤ q ^ n := pow_nonneg hq0.le n
  have hn'0 : 0 ≤ q ^ n' := pow_nonneg hq0.le n'
  have hbn : q ^ b ≤ q ^ n := qpow_anti hq0 hq1 (by omega)
  have hna : q ^ n ≤ q ^ a := qpow_anti hq0 hq1 han
  have hsucc : q ^ n' ≤ q ^ n * q := by
    have h := qpow_anti hq0 hq1 (Nat.succ_le_of_lt hnn')
    rwa [pow_succ] at h
  have hP1 : 0 ≤ (1 - q) * (q ^ n - q ^ b) := mul_nonneg (by linarith) (by linarith)
  have hD : (1 - q) * q ^ b ≤ q ^ n - q ^ n' := by linarith
  have hD0 : 0 ≤ q ^ n - q ^ n' := le_trans (mul_nonneg (by linarith) hQb.le) hD
  have hP2 : 0 ≤ (t - 1) * (q ^ n - q ^ n') := mul_nonneg (by linarith) hD0
  have hP3 : 0 ≤ t * q ^ n' := mul_nonneg (by linarith) hn'0
  have htA : t * q ^ n ≤ 2 * q ^ a := mul_le_mul ht2 hna hn0 (by norm_num)
  have e : x + t * q ^ n - (x + t * q ^ n') = t * (q ^ n - q ^ n') := by ring
  have hnn : 0 ≤ t * (q ^ n - q ^ n') := mul_nonneg (by linarith) hD0
  have hqQ : 0 < q * q ^ b := mul_pos hq0 hQb
  apply key_ne_of_sep hN4
  · rw [e, abs_of_nonneg hnn]; linarith
  · rw [e, abs_of_nonneg hnn]; linarith

/-! ## 6. Boundary count for scales, and constancy between boundaries -/

/-- Auxiliary: the scales `t ∈ [1,2]` at which `x + t ρ` is a grid point inject into
`{0, …, ⌊ρ N⌋}` via `t ↦ ⌊ρ N (t - 1)⌋`. -/
theorem boundary_aux {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    (∀ t ∈ {t : ℝ | 1 ≤ t ∧ t ≤ 2 ∧ ∃ k : ℤ, x + t * ρ = (k : ℝ) / N},
        (fun t : ℝ => ⌊ρ * N * (t - 1)⌋₊) t ∈ (↑(Finset.range (⌊ρ * N⌋₊ + 1)) : Set ℕ)) ∧
      Set.InjOn (fun t : ℝ => ⌊ρ * N * (t - 1)⌋₊)
        {t : ℝ | 1 ≤ t ∧ t ≤ 2 ∧ ∃ k : ℤ, x + t * ρ = (k : ℝ) / N} := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
  have hρN : 0 < ρ * N := mul_pos hρ hNR
  constructor
  · rintro t ⟨h1, h2, -⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : ρ * N * (t - 1) ≤ ρ * N := mul_le_of_le_one_right hρN.le (by linarith)
    exact Nat.lt_add_one_of_le (Nat.floor_mono hle)
  · rintro t ⟨h1, h2, k, hk⟩ t' ⟨h1', h2', k', hk'⟩ hg
    have hg0 : ⌊ρ * N * (t - 1)⌋₊ = ⌊ρ * N * (t' - 1)⌋₊ := hg
    have hg' : ((⌊ρ * N * (t - 1)⌋₊ : ℕ) : ℝ) = ((⌊ρ * N * (t' - 1)⌋₊ : ℕ) : ℝ) := by
      rw [hg0]
    have a1 : ((⌊ρ * N * (t - 1)⌋₊ : ℕ) : ℝ) ≤ ρ * N * (t - 1) :=
      Nat.floor_le (mul_nonneg hρN.le (by linarith))
    have a2 : ρ * N * (t - 1) < ((⌊ρ * N * (t - 1)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have b1 : ((⌊ρ * N * (t' - 1)⌋₊ : ℕ) : ℝ) ≤ ρ * N * (t' - 1) :=
      Nat.floor_le (mul_nonneg hρN.le (by linarith))
    have b2 : ρ * N * (t' - 1) < ((⌊ρ * N * (t' - 1)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have ek : (x + t * ρ) * N = (k : ℝ) := (eq_div_iff hN0).mp hk
    have ek' : (x + t' * ρ) * N = (k' : ℝ) := (eq_div_iff hN0).mp hk'
    have hd1 : ((k - k' : ℤ) : ℝ) < 1 := by
      push_cast; linarith
    have hd2 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by
      push_cast; linarith
    have hkk : k - k' = 0 := by
      have c1 : k - k' < 1 := by exact_mod_cast hd1
      have c2 : -1 < k - k' := by exact_mod_cast hd2
      omega
    have hkkR : (k : ℝ) = (k' : ℝ) := by exact_mod_cast sub_eq_zero.mp hkk
    have hprod : (t - t') * (ρ * N) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact absurd h hρN.ne'

/-- The scales `t ∈ [1,2]` at which `x + t ρ` is a grid point form a finite set. -/
theorem boundary_finite {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    {t : ℝ | 1 ≤ t ∧ t ≤ 2 ∧ ∃ k : ℤ, x + t * ρ = (k : ℝ) / N}.Finite := by
  obtain ⟨hmaps, hinj⟩ := boundary_aux hN hρ x
  exact Set.Finite.of_injOn (fun t ht => hmaps t ht) hinj (Finset.finite_toSet _)

/-- ... and there are at most `⌊ρ N⌋ + 1` of them. -/
theorem boundary_ncard_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    {t : ℝ | 1 ≤ t ∧ t ≤ 2 ∧ ∃ k : ℤ, x + t * ρ = (k : ℝ) / N}.ncard ≤ ⌊ρ * N⌋₊ + 1 := by
  obtain ⟨hmaps, hinj⟩ := boundary_aux hN hρ x
  have h := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at h
  exact h

/-- Between two consecutive boundaries the key of `x + t ρ` is constant in `t`. -/
theorem key_const_between {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) {x t₁ t₂ : ℝ}
    (_h12 : t₁ < t₂)
    (hno : ∀ t, t₁ < t → t < t₂ → ∀ k : ℤ, x + t * ρ ≠ (k : ℝ) / N) :
    ∀ t t', t₁ < t → t < t₂ → t₁ < t' → t' < t₂ →
      key N (x + t * ρ) = key N (x + t' * ρ) := by
  have main : ∀ t t', t₁ < t → t' < t₂ → t ≤ t' →
      key N (x + t' * ρ) = key N (x + t * ρ) := by
    intro t t' ht ht' htt'
    have e : x + t' * ρ = (x + t * ρ) + (t' - t) * ρ := by ring
    rw [e]
    apply key_eq_of_no_grid_point hN (mul_nonneg (sub_nonneg.mpr htt') hρ.le)
    rintro k ⟨hk1, hk2⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * ρ = (k : ℝ) / N - x :=
      ⟨((k : ℝ) / N - x) / ρ, div_mul_cancel₀ _ hρ.ne'⟩
    have hts : t < s := lt_of_mul_lt_mul_right (by linarith : t * ρ < s * ρ) hρ.le
    have hst' : s ≤ t' := le_of_mul_le_mul_right (by linarith : s * ρ ≤ t' * ρ) hρ
    exact hno s (lt_trans ht hts) (lt_of_le_of_lt hst' ht') k (by linarith)
  intro t t' h1 h2 h1' h2'
  rcases le_total t t' with h | h
  · exact (main t t' h1 h2' h).symm
  · exact main t' t h1' h2 h

end F084

#print axioms F084.key_eq_of_no_grid_point
#print axioms F084.sep_center
#print axioms F084.sep_pair
#print axioms F084.boundary_finite
#print axioms F084.boundary_ncard_le
#print axioms F084.key_const_between
#print axioms F084.volume_cellSet
#print axioms F084.volume_unstable_le
#print axioms F084.key_nest
#print axioms F084.gridN_upper
