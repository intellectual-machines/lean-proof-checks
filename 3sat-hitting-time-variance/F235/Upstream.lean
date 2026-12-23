import Mathlib

/-!
# Cap-removal machinery for the random k-SAT hitting time

The declarations in this file are copied verbatim (selected declarations only, namespace
changed from `OAI.RandomKSAT` to `F235.RandomKSAT`) from the openai/math Lean library,
directory `OAI/Probability/SATVariance/` (files `Model`, `ClauseCombinatorics`,
`FirstFailure`, `BlockKilling`, `MarkovReplacement`, `Moments`, `FiniteVariance`,
`CapBridge`, `FailureWindows`), which is distributed under the Apache License 2.0.
They provide the infinite product model and the comparison between the capped and the
uncapped hitting time.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace F235

noncomputable section

open MeasureTheory ProbabilityTheory

namespace RandomKSAT

abbrev Assignment (n : ℕ) := Fin n → Bool

def Clause (n k : ℕ) :=
  (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)

instance clauseFintype (n k : ℕ) : Fintype (Clause n k) := by
  classical
  unfold Clause
  infer_instance

instance clauseMeasurableSpace (n k : ℕ) : MeasurableSpace (Clause n k) := ⊤

instance clauseMeasurableSingletonClass (n k : ℕ) :
    MeasurableSingletonClass (Clause n k) := ⟨fun _ => trivial⟩

def Satisfies {n k : ℕ} (c : Clause n k) (a : Assignment n) : Prop :=
  ∃ v : c.1.1, a v = c.2 v

abbrev Stream (n k : ℕ) := ℕ → Clause n k

def clauseLaw (n k : ℕ) : Measure (Clause n k) := uniformOn Set.univ

def streamLaw (n k : ℕ) : Measure (Stream n k) :=
  Measure.infinitePi (fun _ : ℕ => clauseLaw n k)

def PrefixSAT {n k : ℕ} (ω : Stream n k) (m : ℕ) : Prop :=
  ∃ a : Assignment n, ∀ i < m, Satisfies (ω i) a

def firstFailure {n k : ℕ} (ω : Stream n k) : ℕ∞ :=
  sInf ((fun m : ℕ => (m : ℕ∞)) '' {m | ¬ PrefixSAT ω m})

def H {n k : ℕ} (ω : Stream n k) : ℝ := (firstFailure ω).toNat

def cap (n : ℕ) (B : ℝ) : ℕ := ⌊B * n⌋₊

def T {n k : ℕ} (B : ℝ) (ω : Stream n k) : ℝ :=
  (min (firstFailure ω) (cap n B : ℕ∞)).toNat

def ell (k n : ℕ) : ℝ :=
  if k = 3 then Real.log (Real.exp 1 * n) else 1

def U (k : ℕ) : ℝ := Real.log 2 / (-Real.log (1 - ((2 : ℝ) ^ k)⁻¹))

open scoped Classical ENNReal

lemma support_card (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard k)
    (by intro s; simp)]
  simp

lemma clause_card (n k : ℕ) : Fintype.card (Clause n k) = n.choose k * 2 ^ k := by
  classical
  change Fintype.card ((s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  trans ∑ _ : {s : Finset (Fin n) // s.card = k}, 2 ^ k
  · apply Finset.sum_congr rfl
    intro s _
    rw [s.property]
  · rw [Finset.sum_const, Finset.card_univ, support_card, smul_eq_mul]

lemma clause_nonempty (n k : ℕ) (hkn : k ≤ n) : Nonempty (Clause n k) := by
  rw [← Fintype.card_pos_iff, clause_card]
  exact Nat.mul_pos (Nat.choose_pos hkn) (pow_pos (by decide) _)

lemma clauseLaw_probability (n k : ℕ) (hkn : k ≤ n) :
    IsProbabilityMeasure (clauseLaw n k) := by
  let := clause_nonempty n k hkn
  unfold clauseLaw
  infer_instance

lemma streamLaw_probability (n k : ℕ) (hkn : k ≤ n) :
    IsProbabilityMeasure (streamLaw n k) := by
  let := clauseLaw_probability n k hkn
  unfold streamLaw
  infer_instance

def frozen {n : ℕ} (S : Finset (Assignment n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ a ∈ S, ∀ b ∈ S, a v = b v

def Kills {n k : ℕ} (S : Finset (Assignment n)) (c : Clause n k) : Prop :=
  ∀ a ∈ S, ¬ Satisfies c a

lemma bool_ne_iff (x y : Bool) : x ≠ y ↔ y = !x := by
  cases x <;> cases y <;> decide

lemma kills_iff {n k : ℕ} {S : Finset (Assignment n)} {a₀ : Assignment n}
    (ha₀ : a₀ ∈ S) (c : Clause n k) :
    Kills S c ↔ c.1.1 ⊆ frozen S ∧ ∀ v : c.1.1, c.2 v = !(a₀ v) := by
  classical
  constructor
  · intro h
    have hn : ∀ a ∈ S, ∀ v : c.1.1, a v ≠ c.2 v := by
      intro a ha v he
      exact h a ha ⟨v, he⟩
    refine ⟨?_, fun v => (bool_ne_iff _ _).mp (hn a₀ ha₀ v)⟩
    intro v hv
    simp only [frozen, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha b hb
    have h₁ := (bool_ne_iff _ _).mp (hn a ha ⟨v, hv⟩)
    have h₂ := (bool_ne_iff _ _).mp (hn b hb ⟨v, hv⟩)
    exact Bool.not_injective (h₁.symm.trans h₂)
  · rintro ⟨hs, ht⟩ a ha ⟨v, hv⟩
    have hf := (Finset.mem_filter.mp (hs v.property)).2 a ha a₀ ha₀
    have hne := (bool_ne_iff (a₀ v) (c.2 v)).mpr (ht v)
    exact hne (hf.symm.trans hv)

def killingEquiv {n k : ℕ} {S : Finset (Assignment n)} {a₀ : Assignment n}
    (ha₀ : a₀ ∈ S) :
    {c : Clause n k // Kills S c} ≃
      {s : Finset (Fin n) // s ⊆ frozen S ∧ s.card = k} where
  toFun c := ⟨c.1.1.1, (kills_iff ha₀ c.1).mp c.2 |>.1, c.1.1.2⟩
  invFun s := ⟨⟨⟨s.1, s.2.2⟩, fun v => !(a₀ v)⟩,
    (kills_iff ha₀ _).mpr ⟨s.2.1, fun _ => rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    rcases c with ⟨⟨s, f⟩, hc⟩
    have hf := (kills_iff ha₀ ⟨s, f⟩).mp hc |>.2
    dsimp
    congr 1
    exact funext fun v => (hf v).symm
  right_inv s := by
    apply Subtype.ext
    rfl

lemma killing_card {n k : ℕ} {S : Finset (Assignment n)} (hS : S.Nonempty) :
    Fintype.card {c : Clause n k // Kills S c} = (frozen S).card.choose k := by
  classical
  obtain ⟨a₀, ha₀⟩ := hS
  rw [Fintype.card_congr (killingEquiv ha₀)]
  rw [Fintype.card_of_subtype ((frozen S).powersetCard k) (by intro s; simp)]
  exact Finset.card_powersetCard _ _

lemma count_set_fintype.{u_1} {α : Type u_1} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (s : Set α) :
    Measure.count s = (Fintype.card s : ℝ≥0∞) := by
  rw [Measure.count_apply (Set.toFinite s).measurableSet,
    Set.encard_eq_coe_toFinset_card]
  simp

lemma clauseLaw_kills {n k : ℕ} {S : Finset (Assignment n)} (hS : S.Nonempty) :
    clauseLaw n k {c | Kills S c} =
      ((frozen S).card.choose k : ℝ≥0∞) / ((n.choose k : ℝ≥0∞) * 2 ^ k) := by
  rw [clauseLaw, uniformOn_univ, count_set_fintype]
  have hc : Fintype.card ↑{c : Clause n k | Kills S c} = (frozen S).card.choose k := by
    simpa only [Fintype.card_subtype, Set.mem_ofPred_eq] using (killing_card hS)
  rw [hc, clause_card]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma frozen_singleton {n : ℕ} (a : Assignment n) : frozen {a} = Finset.univ := by
  ext v
  simp [frozen]

lemma clauseLaw_not_satisfies {n k : ℕ} (hkn : k ≤ n) (a : Assignment n) :
    clauseLaw n k {c | ¬ Satisfies c a} = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have he : {c : Clause n k | ¬ Satisfies c a} = {c | Kills {a} c} := by
    ext c
    simp [Kills]
  rw [he, clauseLaw_kills (Finset.singleton_nonempty a), frozen_singleton,
    Finset.card_univ, Fintype.card_fin]
  have hc : (n.choose k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc)
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]

lemma clauseLaw_satisfies {n k : ℕ} (hkn : k ≤ n) (a : Assignment n) :
    clauseLaw n k {c | Satisfies c a} = 1 - ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  let := clauseLaw_probability n k hkn
  have he : {c : Clause n k | Satisfies c a} = {c | ¬ Satisfies c a}ᶜ := by
    ext c
    simp
  rw [he, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _),
    measure_univ, clauseLaw_not_satisfies hkn]

lemma prefixSAT_zero {n k : ℕ} (ω : Stream n k) : PrefixSAT ω 0 :=
  ⟨fun _ => false, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

lemma prefixSAT_mono {n k : ℕ} {ω : Stream n k} {m t : ℕ}
    (h : m ≤ t) : PrefixSAT ω t → PrefixSAT ω m := by
  rintro ⟨a, ha⟩
  exact ⟨a, fun i hi => ha i (hi.trans_le h)⟩

lemma lt_firstFailure_iff {n k : ℕ} (ω : Stream n k) (m : ℕ) :
    (m : ℕ∞) < firstFailure ω ↔ PrefixSAT ω m := by
  constructor
  · intro hm
    by_contra hn
    exact (not_le_of_gt hm) (sInf_le ⟨m, hn, rfl⟩)
  · intro hm
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ firstFailure ω := by
      apply le_sInf
      rintro _ ⟨t, ht, rfl⟩
      have hmt : m < t := by
        by_contra h
        exact ht (prefixSAT_mono (Nat.le_of_not_gt h) hm)
      exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt hmt)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hle

lemma firstFailure_le_iff {n k : ℕ} (ω : Stream n k) (m : ℕ) :
    firstFailure ω ≤ m ↔ ¬ PrefixSAT ω m := by
  rw [← not_lt, lt_firstFailure_iff]

lemma firstFailure_pos {n k : ℕ} (ω : Stream n k) : 0 < firstFailure ω := by
  exact (lt_firstFailure_iff ω 0).mpr (prefixSAT_zero ω)

lemma assignment_survival {n k : ℕ} (hkn : k ≤ n) (a : Assignment n) (m : ℕ) :
    streamLaw n k {ω | ∀ i < m, Satisfies (ω i) a} =
      (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m := by
  let := clauseLaw_probability n k hkn
  have he : {ω : Stream n k | ∀ i < m, Satisfies (ω i) a} =
      Set.pi (Finset.range m) (fun _ => {c : Clause n k | Satisfies c a}) := by
    ext ω
    simp
  rw [he, streamLaw, Measure.infinitePi_pi]
  · simp [clauseLaw_satisfies hkn]
  · intro i _
    exact (Set.toFinite _).measurableSet

lemma first_moment_tail {n k : ℕ} (hkn : k ≤ n) (m : ℕ) :
    streamLaw n k {ω | (m : ℕ∞) < firstFailure ω} ≤
      (2 : ℝ≥0∞) ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m := by
  have he : {ω : Stream n k | (m : ℕ∞) < firstFailure ω} =
      ⋃ a : Assignment n, {ω | ∀ i < m, Satisfies (ω i) a} := by
    ext ω
    simp [lt_firstFailure_iff, PrefixSAT]
  rw [he]
  calc
    _ ≤ ∑ a : Assignment n, streamLaw n k {ω | ∀ i < m, Satisfies (ω i) a} :=
      measure_iUnion_fintype_le _ _
    _ = _ := by simp [assignment_survival hkn]

lemma measurableSet_prefixSAT (n k m : ℕ) :
    MeasurableSet {ω : Stream n k | PrefixSAT ω m} := by
  simp only [PrefixSAT, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact (Set.toFinite {c : Clause n k | Satisfies c a}).measurableSet.preimage
    (measurable_pi_apply i)

lemma firstFailure_eq_succ_iff {n k : ℕ} (ω : Stream n k) (m : ℕ) :
    firstFailure ω = (m + 1 : ℕ) ↔ PrefixSAT ω m ∧ ¬ PrefixSAT ω (m + 1) := by
  rw [← lt_firstFailure_iff, ← firstFailure_le_iff]
  constructor
  · intro h
    rw [h]
    exact ⟨ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m), le_rfl⟩
  · rintro ⟨h₁, h₂⟩
    apply le_antisymm h₂
    exact (ENat.natCast_add_one_le_iff).mpr h₁

lemma measurable_firstFailure (n k : ℕ) :
    Measurable (firstFailure : Stream n k → ℕ∞) := by
  apply ENat.measurable_iff.mpr
  intro m
  cases m with
  | zero =>
    have he : (firstFailure : Stream n k → ℕ∞) ⁻¹' {0} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact ne_of_gt (firstFailure_pos ω)
    simpa only [Nat.cast_zero, he] using MeasurableSet.empty
  | succ m =>
    have he : (firstFailure : Stream n k → ℕ∞) ⁻¹' {↑(m + 1)} =
        {ω | PrefixSAT ω m} ∩ {ω | PrefixSAT ω (m + 1)}ᶜ := by
      ext ω
      exact firstFailure_eq_succ_iff ω m
    rw [he]
    exact (measurableSet_prefixSAT n k m).inter (measurableSet_prefixSAT n k (m+1)).compl

lemma measurable_H (n k : ℕ) : Measurable (H : Stream n k → ℝ) :=
  (measurable_of_countable (fun x : ℕ∞ => (x.toNat : ℝ))).comp (measurable_firstFailure n k)

lemma measurable_T (n k : ℕ) (B : ℝ) : Measurable (T B : Stream n k → ℝ) :=
  (measurable_of_countable (fun x : ℕ∞ => ((min x (cap n B : ℕ∞)).toNat : ℝ))).comp
    (measurable_firstFailure n k)

lemma survival_rate_lt_one (k : ℕ) : (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) < 1 := by
  apply ENNReal.sub_lt_self (by simp) (by simp)
  exact ne_of_gt (ENNReal.inv_pos.mpr (by finiteness))

lemma firstFailure_finite_ae {n k : ℕ} (hkn : k ≤ n) :
    ∀ᵐ ω ∂streamLaw n k, firstFailure ω < ⊤ := by
  have ht : Filter.Tendsto (fun m : ℕ =>
      (2 : ℝ≥0∞) ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (survival_rate_lt_one k))
      (Or.inr (by finiteness : (2 : ℝ≥0∞) ^ n ≠ ⊤))
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro m
  apply le_trans (measure_mono ?_) (first_moment_tail hkn m)
  intro ω hω
  have htop : firstFailure ω = ⊤ := top_unique (not_lt.mp hω)
  change (m : ℕ∞) < firstFailure ω
  rw [htop]
  exact ENat.natCast_lt_top m

lemma T_nonneg {n k : ℕ} (B : ℝ) (ω : Stream n k) : 0 ≤ T B ω := by
  unfold T
  positivity

lemma T_le_cap {n k : ℕ} (B : ℝ) (ω : Stream n k) : T B ω ≤ cap n B := by
  unfold T
  exact_mod_cast ENat.toNat_le_of_le_natCast (min_le_right (firstFailure ω) (cap n B : ℕ∞))

lemma T_memLp {n k : ℕ} (hkn : k ≤ n) (B : ℝ) (p : ℝ≥0∞) :
    MemLp (T B : Stream n k → ℝ) p (streamLaw n k) := by
  let := streamLaw_probability n k hkn
  apply MemLp.of_bound (measurable_T n k B).aestronglyMeasurable (cap n B)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (T_nonneg B ω)]
  exact T_le_cap B ω

lemma rate_toReal (s : ℕ) :
    (1-((2 : ℝ≥0∞)^s)⁻¹).toReal = 1-((2 : ℝ)^s)⁻¹ := by
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num)))
    (by simp)]
  simp

def favg.{u_1} {α : Type u_1} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

lemma prefixLaw {u s : ℕ} (hsu : s ≤ u) (m : ℕ) :
    (streamLaw u s).map (fun ω (i : Fin m) => ω i) =
      uniformOn (Set.univ : Set (Fin m → Clause u s)) := by
  let := clauseLaw_probability u s hsu
  rw [streamLaw, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]
  simpa only [Set.pi_univ, clauseLaw] using
    (uniformOn_pi (f := fun _ : Fin m => (Set.univ : Set (Clause u s)))).symm

lemma real_rate_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 1-((2 : ℝ)^k)⁻¹ := by
  have hp : (2 : ℝ) ≤ (2 : ℝ)^k := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr (by linarith))

lemma real_rate_lt_one (k : ℕ) : 1-((2 : ℝ)^k)⁻¹ < 1 := by
  have h : 0 < ((2 : ℝ)^k)⁻¹ := by positivity
  linarith

lemma measurable_natH (n k : ℕ) :
    Measurable (fun ω : Stream n k => (firstFailure ω).toNat) :=
  (measurable_of_countable fun x : ℕ∞ => x.toNat).comp (measurable_firstFailure n k)

lemma natH_mass_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    ((streamLaw n k).map (fun ω => (firstFailure ω).toNat) {m}).toReal ≤
      ((2 : ℝ)^n/(1-((2 : ℝ)^k)⁻¹))*(1-((2 : ℝ)^k)⁻¹)^m := by
  let := streamLaw_probability n k hkn
  have hq := real_rate_pos hk
  rw [Measure.map_apply (measurable_natH n k) (by measurability)]
  cases m with
  | zero =>
    simp only [pow_zero, mul_one]
    apply (measureReal_le_one (μ := streamLaw n k)).trans
    apply (le_div_iff₀ hq).2
    have hp := one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)
    have hr := real_rate_lt_one k
    linarith
  | succ m =>
    have hs : (fun ω : Stream n k => (firstFailure ω).toNat) ⁻¹' {m+1} ⊆
        {ω | (m : ℕ∞) < firstFailure ω} := by
      intro ω hω
      have he : firstFailure ω = ((m+1 : ℕ) : ℕ∞) :=
        (ENat.toNat_eq_iff (by omega)).mp hω
      change (m : ℕ∞) < firstFailure ω
      rw [he]
      exact_mod_cast Nat.lt_succ_self m
    have hh := ENNReal.toReal_mono (by finiteness)
      ((measure_mono hs).trans (first_moment_tail hkn m))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, rate_toReal] at hh
    apply hh.trans_eq
    rw [pow_succ, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hq.ne']

lemma H_integrable_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (p : ℕ) :
    Integrable (fun ω : Stream n k => (H ω)^p) (streamLaw n k) := by
  let := streamLaw_probability n k hkn
  let ν := (streamLaw n k).map (fun ω => (firstFailure ω).toNat)
  have hp : IsProbabilityMeasure ν := inferInstance
  let q := 1-((2 : ℝ)^k)⁻¹
  have hq := real_rate_pos hk
  have hqNorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq]; exact real_rate_lt_one k
  have hs : Summable (fun m : ℕ => (ν {m}).toReal * ‖(m : ℝ)^p‖) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      ((summable_pow_mul_geometric_of_norm_lt_one p hqNorm).mul_left ((2 : ℝ)^n/q))
    intro m
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)^p)]
    calc
      _ ≤ (((2 : ℝ)^n/q)*q^m)*(m : ℝ)^p :=
        mul_le_mul_of_nonneg_right (natH_mass_bound hk hkn m) (by positivity)
      _ = _ := by ring
  have hi : Integrable (fun m : ℕ => (m : ℝ)^p) ν := by
    rw [← Measure.sum_smul_dirac ν]
    exact integrable_sum_dirac (fun _ => measure_ne_top _ _) hs
  exact hi.comp_measurable (measurable_natH n k)

lemma H_memLp_two {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    MemLp (H : Stream n k → ℝ) 2 (streamLaw n k) :=
  (memLp_two_iff_integrable_sq (measurable_H n k).aestronglyMeasurable).mpr
    (H_integrable_pow hk hkn 2)

def fvariance.{u_1} {α : Type u_1} [Fintype α] (f : α → ℝ) : ℝ :=
  favg (fun a => (f a)^2) - (favg f)^2

lemma integral_uniform.{u_1} {α : Type u_1} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ a, f a ∂uniformOn Set.univ = favg f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum, favg]
  ring

lemma variance_uniform.{u_1} {α : Type u_1} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ProbabilityTheory.variance f (uniformOn Set.univ) = fvariance f := by
  have hm : MemLp f 2 (uniformOn Set.univ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).mpr
      Integrable.of_finite
  rw [variance_eq_sub hm, integral_uniform, integral_uniform]
  rfl

def finiteSAT {n k L : ℕ} (cs : Fin L → Clause n k) (m : ℕ) : Prop :=
  ∃ a : Assignment n, ∀ j : Fin L, j.val < m → Satisfies (cs j) a

def finiteTime {n k L : ℕ} (cs : Fin L → Clause n k) : ℝ :=
  ∑ m : Fin L, if finiteSAT cs m.val then 1 else 0

lemma finiteSAT_stream {n k L m : ℕ} (ω : Stream n k) (hm : m ≤ L) :
    finiteSAT (fun j : Fin L => ω j) m ↔ PrefixSAT ω m := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun j hj => ha ⟨j, hj.trans_le hm⟩ hj⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun j hj => ha j hj⟩

lemma sum_fin_indicator_lt {L N : ℕ} (hN : N ≤ L) :
    (∑ j : Fin L, if j.val < N then (1 : ℝ) else 0) = N := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < N then (1 : ℝ) else 0) L]
  calc
    (∑ j ∈ Finset.range L, if j < N then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range N, if j < N then (1 : ℝ) else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hN)
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [not_lt.mpr hj]
    _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ite_eq_left (Finset.mem_range.mp hj)
    _ = N := by simp

lemma finiteTime_stream {n k L : ℕ} (ω : Stream n k) :
    finiteTime (fun j : Fin L => ω j) = ((min (firstFailure ω) (L : ℕ∞)).toNat : ℝ) := by
  let N := (min (firstFailure ω) (L : ℕ∞)).toNat
  have htop : min (firstFailure ω) (L : ℕ∞) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (by simp))
  have hcoe : (N : ℕ∞) = min (firstFailure ω) (L : ℕ∞) := ENat.natCast_toNat htop
  have hN : N ≤ L := by
    exact_mod_cast (hcoe ▸ min_le_right (firstFailure ω) (L : ℕ∞))
  have hh (m : Fin L) : finiteSAT (fun j : Fin L => ω j) m.val ↔ m.val < N := by
    rw [finiteSAT_stream ω m.isLt.le, ← lt_firstFailure_iff]
    have hm : (m.val : ℕ∞) < (L : ℕ∞) := by exact_mod_cast m.isLt
    rw [← ENat.natCast_lt_natCast, hcoe, lt_min_iff, and_iff_left hm]
  unfold finiteTime
  simp_rw [hh]
  exact sum_fin_indicator_lt hN

lemma T_eq_min_natH_ae {n k : ℕ} (hkn : k ≤ n) (B : ℝ) :
    ∀ᵐ ω ∂streamLaw n k, T B ω = ((min (firstFailure ω).toNat (cap n B) : ℕ) : ℝ) := by
  filter_upwards [firstFailure_finite_ae hkn] with ω hω
  have he := ENat.natCast_toNat (ne_of_lt hω)
  by_cases h : (firstFailure ω).toNat ≤ cap n B
  · have hEN : firstFailure ω ≤ (cap n B : ℕ∞) := by rw [← he]; exact_mod_cast h
    simp only [T, min_eq_left hEN, min_eq_left h]
  · have hEN : (cap n B : ℕ∞) ≤ firstFailure ω := by rw [← he]; exact_mod_cast (le_of_not_ge h)
    simp only [T, min_eq_right hEN, min_eq_right (le_of_not_ge h), ENat.toNat_natCast]

lemma cap_error_eq_nat_ae {n k : ℕ} (hkn : k ≤ n) (B : ℝ) :
    ∀ᵐ ω ∂streamLaw n k, (H ω-T B ω)^2 = (((firstFailure ω).toNat-cap n B : ℕ) : ℝ)^2 := by
  filter_upwards [T_eq_min_natH_ae hkn B] with ω hω
  rw [hω, H, ← Nat.cast_sub (Nat.min_le_left _ _)]
  congr 2
  omega

lemma natH_integral {n k : ℕ} (hkn : k ≤ n) (f : ℕ → ℝ) :
    (∫ ω, f (firstFailure ω).toNat ∂streamLaw n k) =
      ∑' m, ((streamLaw n k).map (fun ω => (firstFailure ω).toNat) {m}).toReal * f m := by
  let := streamLaw_probability n k hkn
  rw [← integral_map (measurable_natH n k).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]
  conv_lhs => rw [
    ← Measure.sum_smul_dirac ((streamLaw n k).map (fun ω => (firstFailure ω).toNat)),
    integral_sum_dirac (fun _ => measure_ne_top _ _)]
  rfl

lemma summable_sub_sq_geometric {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    Summable (fun m : ℕ => ((m-M : ℕ) : ℝ)^2*q^m) := by
  have hn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  apply Summable.of_nonneg_of_le (fun m => by positivity) _
    (summable_pow_mul_geometric_of_norm_lt_one 2 hn)
  intro m
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.sub_le m M) 2) (pow_nonneg hq m)

lemma tsum_sub_sq_geometric {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    (∑' m : ℕ, ((m-M : ℕ) : ℝ)^2*q^m) = q^M * ∑' j : ℕ, (j : ℝ)^2*q^j := by
  have hs := summable_sub_sq_geometric hq hq1 M
  have he := hs.sum_add_tsum_nat_add M
  have hz : ∑ m ∈ Finset.range M, ((m-M : ℕ) : ℝ)^2*q^m = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp only [Nat.sub_eq_zero_of_le (le_of_lt (Finset.mem_range.mp hm)),
      Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  rw [hz, zero_add] at he
  rw [← he, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Nat.add_sub_cancel, pow_add]
  ring

lemma cap_error_geom {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (B : ℝ) :
    (∫ ω : Stream n k, (H ω-T B ω)^2 ∂streamLaw n k) ≤
      ((2 : ℝ)^n * (1-((2 : ℝ)^k)⁻¹)^(cap n B)) /
        (1-((2 : ℝ)^k)⁻¹) * ∑' j : ℕ, (j : ℝ)^2*(1-((2 : ℝ)^k)⁻¹)^j := by
  let q := 1-((2 : ℝ)^k)⁻¹
  have hq : 0 < q := real_rate_pos hk
  have hq1 : q < 1 := real_rate_lt_one k
  rw [integral_congr_ae (cap_error_eq_nat_ae hkn B),
    natH_integral hkn (fun m => (((m-cap n B : ℕ) : ℝ)^2))]
  have hb (m : ℕ) := mul_le_mul_of_nonneg_right (natH_mass_bound hk hkn m)
    (sq_nonneg (((m-cap n B : ℕ) : ℝ)))
  have hs := (summable_sub_sq_geometric hq.le hq1 (cap n B)).mul_left ((2 : ℝ)^n/q)
  have ht : Summable (fun m : ℕ =>
      ((streamLaw n k).map (fun ω => (firstFailure ω).toNat) {m}).toReal *
      (((m-cap n B : ℕ) : ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
    intro m
    calc
      _ ≤ (((2 : ℝ)^n/q)*q^m)*(((m-cap n B : ℕ) : ℝ)^2) := hb m
      _ = _ := by ring
  calc
    _ ≤ ∑' m : ℕ, ((2 : ℝ)^n/q)*((((m-cap n B : ℕ) : ℝ)^2)*q^m) := by
      apply ht.tsum_le_tsum _ hs
      intro m
      convert hb m using 1
      dsimp [q]
      ring
    _ = _ := by rw [tsum_mul_left, tsum_sub_sq_geometric hq.le hq1]; dsimp [q]; ring

lemma U_pos {k : ℕ} (hk : 1 ≤ k) : 0 < U k := by
  have hq := real_rate_pos hk
  have hq1 := real_rate_lt_one k
  exact div_pos (Real.log_pos (by norm_num)) (neg_pos.mpr (Real.log_neg hq hq1))

lemma cap_geometric_uniform {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : U k ≤ B) (n : ℕ) :
    (2 : ℝ)^n * (1-((2 : ℝ)^k)⁻¹)^(cap n B) ≤ (1-((2 : ℝ)^k)⁻¹)⁻¹ := by
  let q := 1-((2 : ℝ)^k)⁻¹
  have hq : 0 < q := real_rate_pos hk
  have hl : Real.log q < 0 := Real.log_neg hq (real_rate_lt_one k)
  have ht : Real.log 2 ≤ B*(-Real.log q) := (div_le_iff₀ (by linarith)).mp hB
  have hf : B*n < (cap n B : ℝ)+1 := Nat.lt_floor_add_one _
  apply (Real.log_le_log_iff (mul_pos (by positivity) (pow_pos hq _)) (inv_pos.mpr hq)).mp
  rw [Real.log_mul (by positivity) (ne_of_gt (pow_pos hq _)), Real.log_pow, Real.log_pow,
    Real.log_inv]
  have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  change _ ≤ -Real.log q
  nlinarith

def bridgeC (k : ℕ) : ℝ := (1-((2 : ℝ)^k)⁻¹)⁻¹^2 *
  ∑' j : ℕ, (j : ℝ)^2*(1-((2 : ℝ)^k)⁻¹)^j

lemma bridgeC_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ bridgeC k := by
  unfold bridgeC
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg (fun j => by positivity [real_rate_pos hk]))

lemma cap_error_uniform {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {B : ℝ} (hB : U k ≤ B) :
    (∫ ω : Stream n k, (H ω-T B ω)^2 ∂streamLaw n k) ≤ bridgeC k := by
  have hq := real_rate_pos hk
  have hb := cap_error_geom hk hkn B
  have hz : 0 ≤ ∑' j : ℕ, (j : ℝ)^2*(1-((2 : ℝ)^k)⁻¹)^j :=
    tsum_nonneg (fun _ => by positivity)
  have hh := mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right hq).mpr (cap_geometric_uniform hk hB n)) hz
  apply hb.trans
  convert hh using 1
  dsimp [bridgeC]
  ring

lemma variance_bridge.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    variance f μ ≤ 2*variance g μ + 2*(∫ ω, (f ω-g ω)^2 ∂μ) := by
  let c := ∫ ω, g ω ∂μ
  have hfc := hf.sub (memLp_const c)
  have hgc := hg.sub (memLp_const c)
  have hfg := hf.sub hg
  have hv := variance_le_expectation_sq hfc.aestronglyMeasurable
  simp only [Pi.sub_apply, Pi.pow_apply] at hv
  change variance (fun ω => f ω-c) μ ≤ (∫ ω, (f ω-c)^2 ∂μ) at hv
  rw [variance_sub_const hf.aestronglyMeasurable] at hv
  have hm := integral_mono hfc.integrable_sq
    ((hgc.integrable_sq.const_mul 2).add (hfg.integrable_sq.const_mul 2))
    (fun ω => by dsimp; nlinarith [sq_nonneg ((f ω-g ω)-(g ω-c))])
  change (∫ ω, (f ω-c)^2 ∂μ) ≤ (∫ ω, 2*(g ω-c)^2+2*(f ω-g ω)^2 ∂μ) at hm
  have hgi : Integrable (fun ω => (g ω-c)^2) μ := hgc.integrable_sq
  have hfgi : Integrable (fun ω => (f ω-g ω)^2) μ := hfg.integrable_sq
  rw [integral_add (hgi.const_mul 2) (hfgi.const_mul 2),
    integral_const_mul, integral_const_mul, ← variance_eq_integral hg.aemeasurable] at hm
  exact hv.trans hm

lemma H_variance_le_cap {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {B : ℝ} (hB : U k ≤ B) :
    variance (H : Stream n k → ℝ) (streamLaw n k) ≤
      2*variance (T B : Stream n k → ℝ) (streamLaw n k)+2*bridgeC k := by
  let := streamLaw_probability n k hkn
  exact (variance_bridge (H_memLp_two hk hkn) (T_memLp hkn B 2)).trans
    (by linarith [cap_error_uniform hk hkn hB])

lemma cap_variance_le_H {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {B : ℝ} (hB : U k ≤ B) :
    variance (T B : Stream n k → ℝ) (streamLaw n k) ≤
      2*variance (H : Stream n k → ℝ) (streamLaw n k)+2*bridgeC k := by
  let := streamLaw_probability n k hkn
  have hh := variance_bridge (T_memLp hkn B 2) (H_memLp_two hk hkn)
  have he : (∫ ω : Stream n k, (T B ω-H ω)^2 ∂streamLaw n k) =
      ∫ ω : Stream n k, (H ω-T B ω)^2 ∂streamLaw n k := by
    congr 1
    funext ω
    ring
  rw [he] at hh
  exact hh.trans (by linarith [cap_error_uniform hk hkn hB])

lemma cap_variance_finite {n k : ℕ} (hkn : k ≤ n) (B : ℝ) :
    variance (T B : Stream n k → ℝ) (streamLaw n k) =
      fvariance (finiteTime (n := n) (k := k) (L := cap n B)) := by
  let := clause_nonempty n k hkn
  have hm : Measurable (fun ω : Stream n k => fun j : Fin (cap n B) => ω j) :=
    Measurable.of_eval (fun j => measurable_pi_apply j.val)
  have he : (T B : Stream n k → ℝ) =
      finiteTime ∘ (fun ω : Stream n k => fun j : Fin (cap n B) => ω j) := by
    funext ω
    exact (finiteTime_stream ω).symm
  rw [he, ← variance_map (measurable_of_countable finiteTime).aemeasurable hm.aemeasurable,
    prefixLaw hkn,variance_uniform]

end RandomKSAT

end

end F235
