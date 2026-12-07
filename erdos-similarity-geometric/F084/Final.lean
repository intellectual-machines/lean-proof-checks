/-
Family 084.  The deterministic end of Section 5 of the paper ("It remains to turn this
estimate ..."): from the averaged estimate `Average q p` to Proposition 2.1.

Steps: open periodic enlargement of each cell set, closed exceptional set, averaging over the
finite probability space, outer regularity, and the hitting argument.  Budget `6p`:
`2p` for the enlarged cell set, `3p` for the exceptional set, `p` for its open cover.
-/
import F084.Interface

namespace F084

open MeasureTheory Set Filter Topology
open scoped Classical

/-- Integer translates of a `1`-periodic set (copy of `periodic_int` in `F084.Reduction`). -/
lemma fin_periodic_int {A : Set ℝ} (hper : ∀ x : ℝ, x + 1 ∈ A ↔ x ∈ A) (j : ℤ) (x : ℝ) :
    x + (j : ℝ) ∈ A ↔ x ∈ A := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : x + (((i : ℤ) + 1 : ℤ) : ℝ) = (x + ((i : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [e, hper]; exact ih
  | pred i ih =>
    have e : x + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(i : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [← hper, e]; exact ih

lemma fin_vol_unit_ne_top (A : Set ℝ) : volume (A ∩ Ico (0 : ℝ) 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)

/-- Outer regularity, periodised: a `1`-periodic set has an open `1`-periodic superset whose
density exceeds the (outer) density of the set by at most `ε`. -/
lemma exists_open_periodic (A : Set ℝ) (hper : ∀ x : ℝ, x + 1 ∈ A ↔ x ∈ A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V : Set ℝ, IsOpen V ∧ (∀ x : ℝ, x + 1 ∈ V ↔ x ∈ V) ∧ A ⊆ V ∧
      volume (V ∩ Ico (0 : ℝ) 1) ≤ volume (A ∩ Ico (0 : ℝ) 1) + ENNReal.ofReal ε := by
  have hε' : ENNReal.ofReal ε ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hε
  obtain ⟨U, hAU, hUo, hUvol⟩ :=
    Set.exists_isOpen_le_add (A ∩ Ico (0 : ℝ) 1) volume hε'
  refine ⟨⋃ m : ℤ, (fun z : ℝ => z + (m : ℝ)) ⁻¹' U, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iUnion fun m => hUo.preimage (continuous_id.add continuous_const)
  · intro x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨m + 1, ?_⟩
      have e : x + (((m + 1 : ℤ)) : ℝ) = x + 1 + (m : ℝ) := by push_cast; ring
      show x + (((m + 1 : ℤ)) : ℝ) ∈ U
      rw [e]; exact hm
    · intro hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨m - 1, ?_⟩
      have e : x + 1 + (((m - 1 : ℤ)) : ℝ) = x + (m : ℝ) := by push_cast; ring
      show x + 1 + (((m - 1 : ℤ)) : ℝ) ∈ U
      rw [e]; exact hm
  · intro x hx
    refine mem_iUnion.mpr ⟨-⌊x⌋, ?_⟩
    show x + ((-⌊x⌋ : ℤ) : ℝ) ∈ U
    refine hAU ⟨(fin_periodic_int hper (-⌊x⌋) x).mpr hx, ?_, ?_⟩
    · push_cast; linarith [Int.floor_le x]
    · push_cast; linarith [Int.lt_floor_add_one x]
  · have hpre : ∀ m : ℤ, volume (((fun z : ℝ => z + (m : ℝ)) ⁻¹' U) ∩ Ico (0 : ℝ) 1) =
        volume (U ∩ Ico (m : ℝ) (m + 1)) := by
      intro m
      have h : (fun z : ℝ => z + (m : ℝ)) ⁻¹' (U ∩ Ico (m : ℝ) (m + 1)) =
          ((fun z : ℝ => z + (m : ℝ)) ⁻¹' U) ∩ Ico (0 : ℝ) 1 := by
        ext x
        simp only [mem_preimage, mem_inter_iff, mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, by linarith, by linarith⟩
      rw [← h]
      exact measure_preimage_add_right volume (m : ℝ) _
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℤ => U ∩ Ico (m : ℝ) (m + 1)) := by
      intro i j hij
      show Disjoint (U ∩ Ico (i : ℝ) (i + 1)) (U ∩ Ico (j : ℝ) (j + 1))
      rw [Set.disjoint_left]
      rintro x ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
      apply hij
      have a : (i : ℝ) < (j : ℝ) + 1 := by linarith
      have b : (j : ℝ) < (i : ℝ) + 1 := by linarith
      have a' : i < j + 1 := by exact_mod_cast a
      have b' : j < i + 1 := by exact_mod_cast b
      omega
    calc volume ((⋃ m : ℤ, (fun z : ℝ => z + (m : ℝ)) ⁻¹' U) ∩ Ico (0 : ℝ) 1)
        = volume (⋃ m : ℤ, (((fun z : ℝ => z + (m : ℝ)) ⁻¹' U) ∩ Ico (0 : ℝ) 1)) := by
          rw [iUnion_inter]
      _ ≤ ∑' m : ℤ, volume (((fun z : ℝ => z + (m : ℝ)) ⁻¹' U) ∩ Ico (0 : ℝ) 1) :=
          measure_iUnion_le _
      _ = ∑' m : ℤ, volume (U ∩ Ico (m : ℝ) (m + 1)) := tsum_congr hpre
      _ = volume (⋃ m : ℤ, U ∩ Ico (m : ℝ) (m + 1)) :=
          (measure_iUnion hdisj fun m => hUo.measurableSet.inter measurableSet_Ico).symm
      _ ≤ volume U := measure_mono (iUnion_subset fun m => inter_subset_left)
      _ ≤ volume (A ∩ Ico (0 : ℝ) 1) + ENNReal.ofReal ε := hUvol

lemma fin_cellSet_periodic (N : ℕ) (b : ℕ → Bool) (x : ℝ) :
    x + 1 ∈ cellSet N b ↔ x ∈ cellSet N b := by
  show b (key N (x + 1)) = true ↔ b (key N x) = true
  unfold key
  rw [Int.fract_add_one]

/-- The density of a cell set is at most the fraction of selected cells. -/
lemma fin_cellSet_vol (N : ℕ) (hN : 0 < N) (b : ℕ → Bool) :
    volume (cellSet N b ∩ Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal ((((Finset.range N).filter (fun k => b k = true)).card : ℝ) / (N : ℝ)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub : cellSet N b ∩ Ico (0 : ℝ) 1 ⊆
      ⋃ k ∈ (Finset.range N).filter (fun k => b k = true),
        Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
    rintro z ⟨hz, hz0, hz1⟩
    have hfr : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz0, hz1⟩
    have hz' : b ⌊(N : ℝ) * z⌋₊ = true := by
      have h0 : b (key N z) = true := hz
      unfold key at h0
      rw [hfr] at h0
      exact h0
    have hnn : (0 : ℝ) ≤ (N : ℝ) * z := mul_nonneg hN'.le hz0
    have hlt : ⌊(N : ℝ) * z⌋₊ < N := by
      rw [Nat.floor_lt hnn]
      nlinarith
    have h1 : ((⌊(N : ℝ) * z⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * z := Nat.floor_le hnn
    have h2 : (N : ℝ) * z < ((⌊(N : ℝ) * z⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    refine mem_iUnion₂.mpr ⟨⌊(N : ℝ) * z⌋₊, ?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hz'⟩
    · rw [div_le_iff₀ hN']; linarith [mul_comm z (N : ℝ)]
    · rw [lt_div_iff₀ hN']; linarith [mul_comm z (N : ℝ)]
  calc volume (cellSet N b ∩ Ico (0 : ℝ) 1)
      ≤ volume (⋃ k ∈ (Finset.range N).filter (fun k => b k = true),
          Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) := measure_mono hsub
    _ ≤ ∑ k ∈ (Finset.range N).filter (fun k => b k = true),
          volume (Ico ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ (Finset.range N).filter (fun k => b k = true), ENNReal.ofReal (1 / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Ico]
        congr 1
        ring
    _ = ENNReal.ofReal
          ((((Finset.range N).filter (fun k => b k = true)).card : ℝ) / (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

/-- Exceptional centres for a target set `B`: some scale `t ∈ [1,2]` misses `B` at every
index of `Idx`. -/
def excSet (Idx : Finset ℕ) (q : ℝ) (B : Set ℝ) : Set ℝ :=
  {x | ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ Idx, x + t * q ^ n ∉ B}

lemma mem_excSet {Idx : Finset ℕ} {q : ℝ} {B : Set ℝ} {x : ℝ} :
    x ∈ excSet Idx q B ↔ ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ Idx, x + t * q ^ n ∉ B := Iff.rfl

/-- For open `B` the exceptional set is closed: it is the projection along the compact
interval `[1,2]` of a closed set. -/
lemma isClosed_excSet (Idx : Finset ℕ) (q : ℝ) {B : Set ℝ} (hB : IsOpen B) :
    IsClosed (excSet Idx q B) := by
  haveI : CompactSpace (Icc (1 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hkey : ∃ C : Set (ℝ × Icc (1 : ℝ) 2), IsClosed C ∧ excSet Idx q B = Prod.fst '' C := by
    refine ⟨⋂ n, ⋂ (_ : n ∈ Idx),
      (fun pr : ℝ × Icc (1 : ℝ) 2 => pr.1 + (pr.2 : ℝ) * q ^ n) ⁻¹' Bᶜ, ?_, ?_⟩
    · exact isClosed_iInter fun n => isClosed_iInter fun _ => hB.isClosed_compl.preimage
        (continuous_fst.add ((continuous_subtype_val.comp continuous_snd).mul continuous_const))
    · ext x
      constructor
      · intro hx
        obtain ⟨t, ht1, ht2, h3⟩ := mem_excSet.mp hx
        refine ⟨(x, ⟨t, ht1, ht2⟩), ?_, rfl⟩
        exact mem_iInter₂.mpr fun n hn => h3 n hn
      · rintro ⟨⟨y, t⟩, hy, rfl⟩
        have hy' := mem_iInter₂.mp hy
        exact mem_excSet.mpr ⟨t.1, t.2.1, t.2.2, fun n hn => hy' n hn⟩
  obtain ⟨C, hC, hEq⟩ := hkey
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace C hC

lemma excSet_periodic (Idx : Finset ℕ) (q : ℝ) {B : Set ℝ}
    (hB : ∀ x : ℝ, x + 1 ∈ B ↔ x ∈ B) (x : ℝ) :
    x + 1 ∈ excSet Idx q B ↔ x ∈ excSet Idx q B := by
  have e : ∀ (t : ℝ) (n : ℕ), x + 1 + t * q ^ n = (x + t * q ^ n) + 1 := fun t n => by ring
  constructor
  · intro hx
    obtain ⟨t, h1, h2, h3⟩ := mem_excSet.mp hx
    refine mem_excSet.mpr ⟨t, h1, h2, fun n hn hmem => h3 n hn ?_⟩
    rw [e, hB]; exact hmem
  · intro hx
    obtain ⟨t, h1, h2, h3⟩ := mem_excSet.mp hx
    refine mem_excSet.mpr ⟨t, h1, h2, fun n hn hmem => h3 n hn ?_⟩
    rw [e, hB] at hmem; exact hmem

/-- A weighted average `≤ c` forces some value `≤ c`. -/
lemma exists_le_of_weighted {Ω : Type} [Fintype Ω] (w f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (c : ℝ) (h : ∑ ω, w ω * f ω ≤ c) : ∃ ω, f ω ≤ c := by
  by_contra hne
  push_neg at hne
  have hex : ∃ ω, 0 < w ω := by
    by_contra h0
    push_neg at h0
    have h00 : ∑ ω, w ω ≤ 0 := Finset.sum_nonpos fun ω _ => h0 ω
    linarith
  obtain ⟨ω0, hω0⟩ := hex
  have hlt : ∑ ω, w ω * c < ∑ ω, w ω * f ω :=
    Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hne ω).le (hw0 ω))
      ⟨ω0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hne ω0) hω0⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hlt
  linarith

/-- The averaging step for the exceptional sets: swap the finite sum with the integral over
`[0,1)`, use the pointwise bound on `S` and the trivial bound off `S`. -/
lemma weighted_exc_le {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (R : Ω → Set ℝ) (hRm : ∀ ω, MeasurableSet (R ω))
    (S : Set ℝ) (hSm : MeasurableSet S) (p : ℝ) (hp0 : 0 ≤ p)
    (hSvol : volume (Sᶜ ∩ Ico (0 : ℝ) 1) ≤ ENNReal.ofReal p)
    (hprob : ∀ x ∈ S, ∑ ω, w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ≤ 2 * p) :
    ∑ ω, w ω * (volume (R ω ∩ Ico (0 : ℝ) 1)).toReal ≤ 3 * p := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Ico (0 : ℝ) 1) := ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hind : ∀ A : Set ℝ, MeasurableSet A →
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ = (volume (A ∩ Ico (0 : ℝ) 1)).toReal := by
    intro A hA
    rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hμ,
      Measure.restrict_apply hA]
  have hint : ∀ A : Set ℝ, MeasurableSet A →
      Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have hsum : ∑ ω, w ω * (volume (R ω ∩ Ico (0 : ℝ) 1)).toReal =
      ∫ x, ∑ ω, w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_finsetSum _ (fun ω _ => (hint _ (hRm ω)).const_mul (w ω))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_const_mul, hind _ (hRm ω)]
  have hbd : ∀ x : ℝ, ∑ ω, w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ≤
      2 * p * (univ : Set ℝ).indicator (fun _ => (1 : ℝ)) x +
        Sᶜ.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have hu : (univ : Set ℝ).indicator (fun _ => (1 : ℝ)) x = 1 :=
      Set.indicator_of_mem (mem_univ x) _
    rw [hu, mul_one]
    by_cases hx : x ∈ S
    · have h0 : Sᶜ.indicator (fun _ => (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem (show x ∉ Sᶜ from fun hc => hc hx) _
      rw [h0, add_zero]
      exact hprob x hx
    · have h1 : Sᶜ.indicator (fun _ => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem (show x ∈ Sᶜ from hx) _
      rw [h1]
      have hle : ∑ ω, w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ≤ ∑ ω, w ω := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have hi : (R ω).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
          by_cases hxR : x ∈ R ω
          · exact (Set.indicator_of_mem hxR (fun _ => (1 : ℝ))).le
          · exact (Set.indicator_of_notMem hxR (fun _ => (1 : ℝ))).le.trans zero_le_one
        calc w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ≤ w ω * 1 :=
              mul_le_mul_of_nonneg_left hi (hw0 ω)
          _ = w ω := mul_one _
      rw [hw1] at hle
      linarith
  have e1 : (volume ((univ : Set ℝ) ∩ Ico (0 : ℝ) 1)).toReal = 1 := by
    rw [univ_inter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have e2 : (volume (Sᶜ ∩ Ico (0 : ℝ) 1)).toReal ≤ p :=
    ENNReal.toReal_le_of_le_ofReal hp0 hSvol
  rw [hsum]
  calc ∫ x, ∑ ω, w ω * (R ω).indicator (fun _ => (1 : ℝ)) x ∂μ
      ≤ ∫ x, (2 * p * (univ : Set ℝ).indicator (fun _ => (1 : ℝ)) x +
          Sᶜ.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
        integral_mono
          (integrable_finsetSum _ fun ω _ => (hint _ (hRm ω)).const_mul (w ω))
          (((hint _ MeasurableSet.univ).const_mul (2 * p)).add (hint _ hSm.compl)) hbd
    _ = 2 * p * (volume ((univ : Set ℝ) ∩ Ico (0 : ℝ) 1)).toReal +
          (volume (Sᶜ ∩ Ico (0 : ℝ) 1)).toReal := by
        rw [integral_add ((hint _ MeasurableSet.univ).const_mul (2 * p)) (hint _ hSm.compl),
          integral_const_mul, hind _ MeasurableSet.univ, hind _ hSm.compl]
    _ ≤ 3 * p := by rw [e1]; linarith

/-- **End of Section 5 of the paper**: the averaged estimate for every budget implies
Proposition 2.1. -/
theorem average_imp_periodic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (h : ∀ p : ℝ, 0 < p → p < 1 → Average q p) : PeriodicHitting q := by
  intro p hp0 hp1
  obtain ⟨N, Idx, Ω, hΩ, w, b, S, hN, hIdx, hw0, hw1, hSm, hSper, hSvol, hdens, hprob⟩ :=
    h p hp0 hp1
  -- Step 1: open periodic enlargements of the cell sets.
  have h1 : ∀ ω, ∃ V : Set ℝ, IsOpen V ∧ (∀ x : ℝ, x + 1 ∈ V ↔ x ∈ V) ∧
      cellSet N (b ω) ⊆ V ∧
      volume (V ∩ Ico (0 : ℝ) 1) ≤
        volume (cellSet N (b ω) ∩ Ico (0 : ℝ) 1) + ENNReal.ofReal p :=
    fun ω => exists_open_periodic _ (fin_cellSet_periodic N (b ω)) hp0
  choose Bp hBo hBper hBsub hBvol using h1
  -- Step 2: the exceptional sets are closed, hence measurable.
  have hRm : ∀ ω, MeasurableSet (excSet Idx q (Bp ω)) :=
    fun ω => (isClosed_excSet Idx q (hBo ω)).measurableSet
  -- Step 3: comparison with the event of `Average`.
  have hle : ∀ (ω : Ω) (x : ℝ), (excSet Idx q (Bp ω)).indicator (fun _ => (1 : ℝ)) x ≤
      (if ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ Idx, x + t * q ^ n ∉ cellSet N (b ω)
        then (1 : ℝ) else 0) := by
    intro ω x
    by_cases hxR : x ∈ excSet Idx q (Bp ω)
    · have hex : ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ Idx, x + t * q ^ n ∉ cellSet N (b ω) := by
        obtain ⟨t, h1, h2, h3⟩ := mem_excSet.mp hxR
        exact ⟨t, h1, h2, fun n hn hmem => h3 n hn (hBsub ω hmem)⟩
      have e : (excSet Idx q (Bp ω)).indicator (fun _ => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hxR _
      exact (e.trans (if_pos hex).symm).le
    · have e : (excSet Idx q (Bp ω)).indicator (fun _ => (1 : ℝ)) x = 0 :=
        Set.indicator_of_notMem hxR _
      rw [e]
      split_ifs <;> norm_num
  -- Step 4: averaging.
  have hRsum : ∑ ω, w ω * (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal ≤ 3 * p :=
    weighted_exc_le w hw0 hw1 (fun ω => excSet Idx q (Bp ω)) hRm S hSm p hp0.le hSvol
      (fun x hx => (Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hle ω x) (hw0 ω)).trans (hprob x hx))
  have hBreal : ∀ ω, (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal ≤
      (((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ) + p := by
    intro ω
    refine ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp0.le) ?_
    rw [ENNReal.ofReal_add (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp0.le]
    exact (hBvol ω).trans (add_le_add (fin_cellSet_vol N hN (b ω)) le_rfl)
  have hBsum : ∑ ω, w ω * (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal ≤ 2 * p := by
    have e : ∑ ω, w ω *
        ((((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ) + p) =
        ∑ ω, w ω * ((((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ))
          + p := by
      have e0 : ∑ ω, w ω *
          ((((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ) + p) =
          ∑ ω, (w ω * ((((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ))
            + w ω * p) := Finset.sum_congr rfl fun ω _ => mul_add _ _ _
      rw [e0, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    have hmono : ∑ ω, w ω * (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal ≤ ∑ ω, w ω *
        ((((Finset.range N).filter (fun k => b ω k = true)).card : ℝ) / (N : ℝ) + p) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hBreal ω) (hw0 ω)
    linarith
  -- Step 5: a good sample point.
  have hsplit : ∑ ω, w ω * ((volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal +
      (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal) =
      ∑ ω, w ω * (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal +
        ∑ ω, w ω * (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _
  obtain ⟨ω, hω⟩ := exists_le_of_weighted w
    (fun ω => (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal +
      (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal) hw0 hw1 (5 * p)
    (by rw [hsplit]; linarith)
  have hω' : (volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal +
      (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal ≤ 5 * p := hω
  -- Step 6: open periodic cover of the exceptional set.
  obtain ⟨V, hVo, hVper, hVsub, hVvol⟩ :=
    exists_open_periodic (excSet Idx q (Bp ω)) (excSet_periodic Idx q (hBper ω)) hp0
  -- Step 7: the hitting set.
  refine ⟨Bp ω ∪ V, (hBo ω).union hVo, ?_, ?_, ?_⟩
  · intro x
    rw [mem_union, mem_union, hBper ω x, hVper x]
  · calc volume ((Bp ω ∪ V) ∩ Ico (0 : ℝ) 1)
        ≤ volume (Bp ω ∩ Ico (0 : ℝ) 1) + volume (V ∩ Ico (0 : ℝ) 1) := by
          rw [union_inter_distrib_right]; exact measure_union_le _ _
      _ ≤ volume (Bp ω ∩ Ico (0 : ℝ) 1) +
            (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1) + ENNReal.ofReal p) :=
          add_le_add le_rfl hVvol
      _ = ENNReal.ofReal ((volume (Bp ω ∩ Ico (0 : ℝ) 1)).toReal +
            (volume (excSet Idx q (Bp ω) ∩ Ico (0 : ℝ) 1)).toReal + p) := by
          rw [ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hp0.le,
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (fin_vol_unit_ne_top _),
            ENNReal.ofReal_toReal (fin_vol_unit_ne_top _), add_assoc]
      _ ≤ ENNReal.ofReal (6 * p) := ENNReal.ofReal_le_ofReal (by linarith)
  · intro x t ht1 ht2
    by_cases hx : x ∈ excSet Idx q (Bp ω)
    · have hxV : x ∈ V := hVsub hx
      have ht : Tendsto (fun n : ℕ => x + t * q ^ n) atTop (𝓝 (x + t * 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1))
      rw [mul_zero, add_zero] at ht
      have hev : ∀ᶠ n : ℕ in atTop, x + t * q ^ n ∈ V :=
        ht.eventually_mem (hVo.mem_nhds hxV)
      obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
      exact ⟨n, hn.2, Or.inr hn.1⟩
    · have hex : ∃ n ∈ Idx, x + t * q ^ n ∈ Bp ω := by
        by_contra hno
        push_neg at hno
        exact hx (mem_excSet.mpr ⟨t, ht1, ht2, hno⟩)
      obtain ⟨n, hn, hmem⟩ := hex
      exact ⟨n, hIdx n hn, Or.inl hmem⟩

end F084

#print axioms F084.average_imp_periodic
