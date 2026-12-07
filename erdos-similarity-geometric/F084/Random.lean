/-
Family 084: the random construction (Sections 3, 4 and Lemma 5.1 of the paper, with the
parameter choice from the proof of Proposition 2.1) delivers `Average q p`.
-/
import F084.RandomTree

namespace F084

open MeasureTheory Set
open scoped Classical

theorem Par.τ_congr (P P' : Par) (hm : P.m = P'.m) (hg : P.g = P'.g) (hr : P.r0 = P'.r0) :
    ∀ h, P.τ h = P'.τ h
  | 0 => rfl
  | h + 1 => by
    show (P.m + 1) * (P.r0 + P.τ h + P.g + P.τ h) = (P'.m + 1) * (P'.r0 + P'.τ h + P'.g + P'.τ h)
    rw [Par.τ_congr P P' hm hg hr h, hm, hg, hr]

/-- Choice of the window length `r₀` (equation (5.6) of the paper). -/
theorem exists_r0 (q p : ℝ) (m : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hm : (1 - p / 2) ^ m < q ^ 2) :
    ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
      (1 + (m : ℝ) * r * (1 + 2 * cq q * (q⁻¹) ^ (2 * r))) * (1 - p / 2) ^ (m * r) ≤ p := by
  have hc : 0 ≤ cq q := by linarith [cq_ge_four hq0 hq1]
  have ha0 : 0 ≤ (1 - p / 2) ^ m := pow_nonneg (by linarith) _
  have hinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
  have hX1 : 1 ≤ (q⁻¹) ^ 2 := one_le_pow₀ hinv
  have hqq : q ^ 2 * (q⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
  have hθ0 : 0 ≤ (1 - p / 2) ^ m * (q⁻¹) ^ 2 := mul_nonneg ha0 (by positivity)
  have hθ1 : (1 - p / 2) ^ m * (q⁻¹) ^ 2 < 1 := by
    calc (1 - p / 2) ^ m * (q⁻¹) ^ 2 < q ^ 2 * (q⁻¹) ^ 2 :=
          mul_lt_mul_of_pos_right hm (by positivity)
      _ = 1 := hqq
  have haθ : (1 - p / 2) ^ m ≤ (1 - p / 2) ^ m * (q⁻¹) ^ 2 := le_mul_of_one_le_right ha0 hX1
  have lim : Filter.Tendsto (fun r : ℕ => ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r
      + ((m : ℝ) + 2 * cq q * m) * ((r : ℝ) * ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    have h2 := tendsto_self_mul_const_pow_of_abs_lt_one
      (r := (1 - p / 2) ^ m * (q⁻¹) ^ 2) (by rw [abs_of_nonneg hθ0]; exact hθ1)
    simpa using h1.add (h2.const_mul ((m : ℝ) + 2 * cq q * m))
  obtain ⟨r1, hr1⟩ := Filter.eventually_atTop.mp (lim.eventually (gt_mem_nhds hp0))
  refine ⟨r1, fun r hr => ?_⟩
  have h := hr1 r hr
  have e1 : (1 - p / 2) ^ (m * r) = ((1 - p / 2) ^ m) ^ r := pow_mul _ _ _
  have e2 : (q⁻¹) ^ (2 * r) = ((q⁻¹) ^ 2) ^ r := pow_mul _ _ _
  have e3 : ((1 - p / 2) ^ m) ^ r * ((q⁻¹) ^ 2) ^ r = ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r :=
    (mul_pow _ _ _).symm
  have h4 : ((1 - p / 2) ^ m) ^ r ≤ ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r :=
    pow_le_pow_left₀ ha0 haθ r
  have h5 : (m : ℝ) * r * ((1 - p / 2) ^ m) ^ r
      ≤ (m : ℝ) * r * ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [e1, e2]
  calc (1 + (m : ℝ) * r * (1 + 2 * cq q * ((q⁻¹) ^ 2) ^ r)) * ((1 - p / 2) ^ m) ^ r
      = ((1 - p / 2) ^ m) ^ r + (m : ℝ) * r * ((1 - p / 2) ^ m) ^ r
        + 2 * cq q * m * r * (((1 - p / 2) ^ m) ^ r * ((q⁻¹) ^ 2) ^ r) := by ring
    _ ≤ ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r + (m : ℝ) * r * ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r
        + 2 * cq q * m * r * ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r := by
        rw [e3]; linarith
    _ = ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r
        + ((m : ℝ) + 2 * cq q * m) * ((r : ℝ) * ((1 - p / 2) ^ m * (q⁻¹) ^ 2) ^ r) := by ring
    _ ≤ p := h.le

/-- Choice of the gap `g`. -/
theorem exists_g (q p : ℝ) (K : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) :
    ∃ g : ℕ, (K : ℝ) * (4 * cq q * q ^ (g + 1)) ≤ p := by
  have hc : 0 ≤ cq q := by linarith [cq_ge_four hq0 hq1]
  have hC : 0 ≤ (K : ℝ) * (4 * cq q) := by positivity
  obtain ⟨g, hg⟩ := exists_pow_lt_of_lt_one
    (div_pos hp0 (by linarith : (0 : ℝ) < (K : ℝ) * (4 * cq q) + 1)) hq1
  refine ⟨g, ?_⟩
  rw [lt_div_iff₀ (by linarith)] at hg
  have h1 : q ^ (g + 1) ≤ q ^ g := pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ g)
  have h2 : 0 < q ^ (g + 1) := pow_pos hq0 _
  nlinarith

/-- The construction with all parameters fixed. -/
theorem average_of_par (P : Par) (hP : P.Ok) (d : ℕ) (hB : P.c0 + P.τ d ≤ P.B)
    (hD : ∀ r : ℕ, P.r0 ≤ r → P.Dn r * (1 - P.p / 2) ^ (P.m * r) ≤ P.p)
    (hd : (1 - (1 / 2 : ℝ) ^ P.m) ^ d ≤ P.p)
    (hg : ((Par.Kc P.m d : ℕ) : ℝ) * (4 * cq P.q * P.q ^ (P.g + 1)) ≤ P.p) :
    Average P.q P.p := by
  have hNpos : 0 < P.N := Nat.succ_pos _
  have hNR : (0 : ℝ) < P.N := by exact_mod_cast hNpos
  have hcell : ∀ (ω : P.Om d) (z : ℝ),
      P.mem d P.c0 ω (((key P.N z : ℕ) : ℝ) / P.N) = P.mem d P.c0 ω z := by
    intro ω z
    refine P.mem_congr hP d P.c0 ω P.B _ _ hB ?_
    have hG : P.G P.B = P.N := hP.hN.symm
    rw [hG]
    have e : (P.N : ℝ) * (((key P.N z : ℕ) : ℝ) / P.N) = (key P.N z : ℕ) := by
      field_simp
    refine key_eq_of_cell hNpos 0 (key P.N z) (key_lt hNpos z) ?_ ?_
    · rw [e]; simp
    · rw [e]; simp
  refine ⟨P.N, P.Idx d P.c0, P.Om d, inferInstance, P.wO d,
    fun ω k => P.mem d P.c0 ω ((k : ℝ) / P.N), {x | ∀ l ∈ P.LS d P.c0, P.StabAt x l},
    hNpos, ?_, P.wO_nonneg hP d, P.sum_wO d, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨l, _, hl⟩ := P.idx_gt d _ n hn
    omega
  · have e : {x : ℝ | ∀ l ∈ P.LS d P.c0, P.StabAt x l}
        = ⋂ l ∈ P.LS d P.c0, (unstable (P.G (l - P.g)) (2 * P.q ^ (l + 1)))ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      rfl
    rw [e]
    exact Finset.measurableSet_biInter _ (fun l _ => (measurableSet_unstable _ _).compl)
  · intro x
    exact ⟨fun h l hl hx => h l hl ((unstable_periodic (gridN_pos _ _) _ x).mpr hx),
      fun h l hl hx => h l hl ((unstable_periodic (gridN_pos _ _) _ x).mp hx)⟩
  · have hsub : {x : ℝ | ∀ l ∈ P.LS d P.c0, P.StabAt x l}ᶜ ∩ Ico (0 : ℝ) 1
        ⊆ ⋃ l ∈ P.LS d P.c0, (unstable (P.G (l - P.g)) (2 * P.q ^ (l + 1)) ∩ Ico (0 : ℝ) 1) := by
      rintro x ⟨hx, hx01⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨l, hl, hns⟩ := hx
      exact Set.mem_iUnion₂.mpr ⟨l, hl, not_not.mp hns, hx01⟩
    have hbound : ∀ l ∈ P.LS d P.c0,
        ((P.G (l - P.g) : ℕ) : ℝ) * (2 * P.q ^ (l + 1)) ≤ 4 * cq P.q * P.q ^ (P.g + 1) := by
      intro l hl
      have hlg := P.LS_ge d _ l hl
      have e : l + 1 = (l - P.g) + (P.g + 1) := by omega
      have h1 := P.grid_pow hP (n := l - P.g) (b := l - P.g) (k := 0) le_rfl (by omega)
      simp only [pow_zero, mul_one] at h1
      have h2 : 0 ≤ P.q ^ (P.g + 1) := pow_nonneg hP.q0.le _
      rw [e, pow_add]
      calc ((P.G (l - P.g) : ℕ) : ℝ) * (2 * (P.q ^ (l - P.g) * P.q ^ (P.g + 1)))
          = 2 * (((P.G (l - P.g) : ℕ) : ℝ) * P.q ^ (l - P.g)) * P.q ^ (P.g + 1) := by ring
        _ ≤ 2 * (2 * cq P.q) * P.q ^ (P.g + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) h2
        _ = 4 * cq P.q * P.q ^ (P.g + 1) := by ring
    have hc : 0 ≤ cq P.q := by linarith [cq_ge_four hP.q0 hP.q1]
    have hcc : 0 ≤ 4 * cq P.q * P.q ^ (P.g + 1) :=
      mul_nonneg (by positivity) (pow_nonneg hP.q0.le _)
    calc volume ({x : ℝ | ∀ l ∈ P.LS d P.c0, P.StabAt x l}ᶜ ∩ Ico (0 : ℝ) 1)
        ≤ volume (⋃ l ∈ P.LS d P.c0,
            (unstable (P.G (l - P.g)) (2 * P.q ^ (l + 1)) ∩ Ico (0 : ℝ) 1)) := measure_mono hsub
      _ ≤ ∑ l ∈ P.LS d P.c0,
            volume (unstable (P.G (l - P.g)) (2 * P.q ^ (l + 1)) ∩ Ico (0 : ℝ) 1) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _l ∈ P.LS d P.c0, ENNReal.ofReal (4 * cq P.q * P.q ^ (P.g + 1)) :=
          Finset.sum_le_sum (fun l hl =>
            (volume_unstable_le (gridN_pos _ _)
              (mul_nonneg (by norm_num) (pow_nonneg hP.q0.le _))).trans
              (ENNReal.ofReal_le_ofReal (hbound l hl)))
      _ = ENNReal.ofReal (((P.LS d P.c0).card : ℝ) * (4 * cq P.q * P.q ^ (P.g + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal P.p := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hg)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.LS_card d P.c0) hcc
  · dsimp only
    have e : ∀ ω : P.Om d,
        P.wO d ω * ((((Finset.range P.N).filter
          (fun k : ℕ => P.mem d P.c0 ω ((k : ℝ) / P.N) = true)).card : ℝ) / (P.N : ℝ))
        = (∑ k ∈ Finset.range P.N,
            P.wO d ω * (if P.mem d P.c0 ω ((k : ℝ) / P.N) = true then (1 : ℝ) else 0)) / P.N := by
      intro ω
      rw [Finset.card_filter]
      push_cast
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_congr rfl (fun ω _ => e ω), ← Finset.sum_div, Finset.sum_comm,
      Finset.sum_congr rfl (fun k _ => P.Ex_mem hP d P.c0 hB _), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hNR.ne']
  · intro x hx
    dsimp only
    have hpt : ∀ ω : P.Om d,
        (if ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ P.Idx d P.c0,
            x + t * P.q ^ n ∉ cellSet P.N (fun k => P.mem d P.c0 ω ((k : ℝ) / P.N))
          then (1 : ℝ) else 0)
        ≤ (if P.Miss d P.c0 ω x then (1 : ℝ) else 0) := by
      intro ω
      by_cases hbad : ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ P.Idx d P.c0,
            x + t * P.q ^ n ∉ cellSet P.N (fun k => P.mem d P.c0 ω ((k : ℝ) / P.N))
      · obtain ⟨t, ht1, ht2, hall⟩ := hbad
        have hM : P.Miss d P.c0 ω x := by
          refine P.miss_of_bad hP d P.c0 ω x hx ⟨t, ht1, ht2, fun n hn => ?_⟩
          have h2 : ¬ (P.mem d P.c0 ω (((key P.N (x + t * P.q ^ n) : ℕ) : ℝ) / P.N) = true) :=
            hall n hn
          rw [hcell] at h2
          exact Bool.eq_false_iff.mpr h2
        rw [if_pos hM, if_pos ⟨t, ht1, ht2, hall⟩]
      · rw [if_neg hbad]
        split_ifs <;> norm_num
    calc ∑ ω, P.wO d ω *
          (if ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ P.Idx d P.c0,
            x + t * P.q ^ n ∉ cellSet P.N (fun k => P.mem d P.c0 ω ((k : ℝ) / P.N))
          then (1 : ℝ) else 0)
        ≤ ∑ ω, P.wO d ω * (if P.Miss d P.c0 ω x then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (P.wO_nonneg hP d ω))
      _ ≤ P.p + (1 - (1 / 2) ^ P.m) ^ d := P.miss_bound hP hD d P.c0 le_rfl hB x
      _ ≤ 2 * P.p := by linarith

/-- **Sections 3, 4 and Lemma 5.1 with the parameter choice**: the random construction. -/
theorem average (q p : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Average q p := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pow_pos hq0 2) (by linarith : 1 - p / 2 < 1)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hp0
    (by have : (0 : ℝ) < (1 / 2) ^ m := by positivity
        linarith : 1 - (1 / 2 : ℝ) ^ m < 1)
  obtain ⟨r0, hr0⟩ := exists_r0 q p m hq0 hq1 hp0 hp1 hm
  obtain ⟨g, hg⟩ := exists_g q p (Par.Kc m d) hq0 hq1 hp0
  obtain ⟨c0, hc0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 8) hq1
  have hτ := Par.τ_congr
    ⟨q, p, m, g, r0, c0, c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d,
      gridN q (c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d) - 1⟩
    ⟨q, p, m, g, r0, c0, 0, 0⟩ rfl rfl rfl d
  have hP : (⟨q, p, m, g, r0, c0, c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d,
      gridN q (c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d) - 1⟩ : Par).Ok := by
    refine ⟨hq0, hq1, hp0, hp1, ?_, ?_⟩
    · show 2 * q ^ c0 ≤ 1 / 4
      linarith
    · show gridN q (c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d) - 1 + 1
        = gridN q (c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d)
      have := gridN_pos q (c0 + (⟨q, p, m, g, r0, c0, 0, 0⟩ : Par).τ d)
      omega
  exact average_of_par _ hP d (by rw [hτ]) (fun r hr => hr0 r hr) hd.le hg

end F084

#print axioms F084.average
