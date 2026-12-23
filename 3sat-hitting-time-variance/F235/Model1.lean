import F235.Resample

/-!
# The resampled model at a fixed exposure: root tests (Section 3.2 of the paper)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n L : ℕ}

/-- Assignments satisfying the clauses `F j`, `j < m`, `j ≠ i`. -/
def solSkip (i : Fin L) (F : Fin L → Finset (Lit n)) (m : ℕ) : Finset (Asg n) :=
  univ.filter (fun a => ∀ j : Fin L, j.1 < m → j ≠ i → LSat (F j) a)

/-- The event `A_m`: the omitted-clause prefix is satisfiable, but not together with `c0`. -/
def Aev (c0 : Finset (Lit n)) (i : Fin L) (F : Fin L → Finset (Lit n)) (m : ℕ) : Prop :=
  (solSkip i F m).Nonempty ∧ ∀ a ∈ solSkip i F m, ¬ LSat c0 a

/-- The delay `D_i` caused by the clause `c0` at index `i`. -/
def Dn (c0 : Finset (Lit n)) (i : Fin L) (F : Fin L → Finset (Lit n)) : ℕ :=
  (univ.filter (fun m : Fin L => i.1 < m.1 ∧ Aev c0 i F m.1)).card

lemma root_true {c0 : Finset (Lit n)} (hc0 : IsCl Finset.univ 3 c0) {a : Asg n}
    (ha : ¬ LSat c0 a) {l : Lit n} (hl1 : l.1 ∈ vars c0) (hl : l ∉ c0) : a l.1 = l.2 := by
  obtain ⟨v, s⟩ := l
  obtain ⟨b, hb⟩ := mem_vars.mp hl1
  have h1 : a v ≠ b := fun h => ha ⟨(v, b), hb, h⟩
  have h2 : b ≠ s := fun h => hl (h ▸ hb)
  show a v = s
  revert h1 h2
  cases a v <;> cases b <;> cases s <;> simp

def negL (l : Lit n) : Lit n := (l.1, !l.2)

lemma negL_inj {a b : Lit n} (h : negL a = negL b) : a = b := by
  obtain ⟨v, s⟩ := a
  obtain ⟨v', s'⟩ := b
  simp only [negL, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  rw [Bool.not_inj h2]

section model
variable (c0 : Finset (Lit n)) (i : Fin L) (ω : Fin L → C3 n)

def stepSat (c k : Finset (Lit n)) (a : Asg n) : Prop :=
  if isOrd c0 c then LSat k a else if isTst c0 c then True else LSat c a

/-- The set `S_m`: assignments falsifying `c0` and satisfying the omitted prefix. -/
def Sset (κ : Fin L → K3 c0) (m : ℕ) : Finset (Asg n) :=
  univ.filter (fun a => ¬ LSat c0 a ∧
    ∀ j : Fin L, j.1 < m → j ≠ i → stepSat c0 (ω j).1 (κ j).1 a)

/-- The resampled clause sequence as literal sets. -/
def Fm (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) : Fin L → Finset (Lit n) :=
  fun j => phi c0 (ω j).1 (κ j).1 (θ j).1

/-- Number of indices other than `i` meeting a root. -/
def Zc : ℕ := (univ.filter (fun j : Fin L => j ≠ i ∧ ¬ isOrd c0 (ω j).1)).card

/-- Number of collisions. -/
def Vc : ℕ := (univ.filter (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card)).card

def dpar : ℕ := max 1 (Zc c0 i ω)

lemma lsat_phi_iff (hc0 : IsCl Finset.univ 3 c0) {c k t : Finset (Lit n)} {a : Asg n}
    (ha : ¬ LSat c0 a) : LSat (phi c0 c k t) a ↔ stepSat c0 c k a := by
  unfold phi stepSat
  split_ifs with h1 h2
  · rfl
  · simp only [iff_true]
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp h2.1
    have hlm : l ∈ rootL c0 c := hl ▸ Finset.mem_singleton_self l
    exact ⟨l, Finset.mem_union_left _ hlm,
      root_true hc0 ha (mem_rootL.mp hlm).2 (Finset.disjoint_left.mp h2.2 hlm)⟩
  · rfl

lemma Sset_eq (hc0 : IsCl Finset.univ 3 c0) (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) (m : ℕ) :
    Sset c0 i ω κ m = (solSkip i (Fm c0 ω κ θ) m).filter (fun a => ¬ LSat c0 a) := by
  ext a
  simp only [Sset, solSkip, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨fun j hj hji => (lsat_phi_iff c0 hc0 h0).mpr (h j hj hji), h0⟩
  · rintro ⟨h, h0⟩
    exact ⟨h0, fun j hj hji => (lsat_phi_iff c0 hc0 h0).mp (h j hj hji)⟩

lemma Aev_Sset_nonempty (hc0 : IsCl Finset.univ 3 c0) (κ : Fin L → K3 c0) (θ : Fin L → K2 c0)
    (m : ℕ) (hA : Aev c0 i (Fm c0 ω κ θ) m) : (Sset c0 i ω κ m).Nonempty := by
  rw [Sset_eq c0 i ω hc0 κ θ m]
  obtain ⟨⟨a, ha⟩, h⟩ := hA
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, h a ha⟩⟩

lemma Sset_anti (κ : Fin L → K3 c0) {m m' : ℕ} (h : m ≤ m') :
    Sset c0 i ω κ m' ⊆ Sset c0 i ω κ m := by
  intro a ha
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨ha.1, fun j hj hji => ha.2 j (lt_of_lt_of_le hj h) hji⟩

lemma Sset_update_ge (κ : Fin L → K3 c0) {m : ℕ} {s : Fin L} (hs : m ≤ s.1) (a : K3 c0) :
    Sset c0 i ω (Function.update κ s a) m = Sset c0 i ω κ m := by
  ext z
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
  have e : ∀ j : Fin L, j.1 < m → Function.update κ s a j = κ j := by
    intro j hj
    exact Function.update_of_ne (fun h => by rw [h] at hj; omega) _ _
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj hji => by have := h j hj hji; rwa [e j hj] at this⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun j hj hji => by rw [e j hj]; exact h j hj hji⟩

lemma Sset_step (κ : Fin L → K3 c0) {s : Fin L} (hsi : s ≠ i) (ho : isOrd c0 (ω s).1)
    (a : K3 c0) :
    Sset c0 i ω (Function.update κ s a) (s.1 + 1) = restr (Sset c0 i ω κ s.1) a.1 := by
  ext z
  simp only [Sset, restr, Finset.mem_filter, Finset.mem_univ, true_and]
  have e : ∀ j : Fin L, j.1 < s.1 → Function.update κ s a j = κ j := by
    intro j hj
    exact Function.update_of_ne (fun h => by rw [h] at hj; omega) _ _
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨⟨h0, fun j hj hji => ?_⟩, ?_⟩
    · have := h j (by omega) hji
      rwa [e j hj] at this
    · have := h s (by omega) hsi
      rw [Function.update_self] at this
      simpa only [stepSat, if_pos ho] using this
  · rintro ⟨⟨h0, h⟩, hs⟩
    refine ⟨h0, fun j hj hji => ?_⟩
    by_cases hjs : j = s
    · subst hjs
      rw [Function.update_self]
      simpa only [stepSat, if_pos ho] using hs
    · have hlt : j.1 < s.1 := by
        have : j.1 ≠ s.1 := fun h => hjs (Fin.ext h)
        omega
      rw [e j hlt]; exact h j hlt hji

/-- The test parts indexed by `J` kill `S`. -/
def killEv (S : Finset (Asg n)) (J : Finset (Fin L)) (θ : Fin L → K2 c0) : Prop :=
  ∀ z ∈ S, ∃ j ∈ J, ¬ LSat (θ j).1 z

lemma kill_prob [Nonempty (K2 c0)] (J : Finset (Fin L)) : ∀ S : Finset (Asg n),
    avg (fun θ : Fin L → K2 c0 => if killEv c0 S J θ then (1 : ℝ) else 0)
      ≤ q (Uset c0) J.card S := by
  induction J using Finset.induction_on with
  | empty =>
    intro S
    have : ∀ θ : Fin L → K2 c0, (if killEv c0 S ∅ θ then (1 : ℝ) else 0) = kill0 S := by
      intro θ
      unfold kill0 killEv
      by_cases hS : S = ∅
      · simp [hS]
      · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        rw [if_neg hS, if_neg]
        intro h
        obtain ⟨j, hj, _⟩ := h z hz
        simp at hj
    simp only [this, avg_const, Finset.card_empty]
    exact le_rfl
  | insert j J hj ih =>
    intro S
    rw [← avg_cavg j]
    have hc : cavg j (fun θ : Fin L → K2 c0 => if killEv c0 S (insert j J) θ then (1 : ℝ) else 0)
        = fun θ => avg (fun t : K2 c0 => if killEv c0 (restr S t.1) J θ then (1 : ℝ) else 0) := by
      funext θ
      unfold cavg
      congr 1; funext t
      have : killEv c0 S (insert j J) (Function.update θ j t) ↔ killEv c0 (restr S t.1) J θ := by
        unfold killEv restr
        constructor
        · intro h z hz
          rw [Finset.mem_filter] at hz
          obtain ⟨j', hj', hns⟩ := h z hz.1
          rcases Finset.mem_insert.mp hj' with rfl | hj'
          · rw [Function.update_self] at hns; exact absurd hz.2 hns
          · have : j' ≠ j := fun e => hj (e ▸ hj')
            rw [Function.update_of_ne this] at hns
            exact ⟨j', hj', hns⟩
        · intro h z hz
          by_cases hs : LSat t.1 z
          · obtain ⟨j', hj', hns⟩ := h z (Finset.mem_filter.mpr ⟨hz, hs⟩)
            have : j' ≠ j := fun e => hj (e ▸ hj')
            exact ⟨j', Finset.mem_insert_of_mem hj', by rw [Function.update_of_ne this]; exact hns⟩
          · exact ⟨j, Finset.mem_insert_self _ _, by rw [Function.update_self]; exact hs⟩
      simp only [this]
    rw [hc, avg_comm, Finset.card_insert_of_notMem hj, q_succ]
    exact avg_mono fun t => ih _

/-- Availability of a root literal: no collision has its negation as unique true root literal. -/
def availP (l0 : Lit n) : Prop :=
  ∀ j : Fin L, j ≠ i → 2 ≤ (rootL c0 (ω j).1).card → rootL c0 (ω j).1 \ c0 ≠ {negL l0}

def avail : Finset (Lit n) := c0.filter (availP c0 i ω)

/-- Test indices before `m` for the root literal `l0`. -/
def testIdx (m : ℕ) (l0 : Lit n) : Finset (Fin L) :=
  univ.filter (fun j => j.1 < m ∧ j ≠ i ∧ isTst c0 (ω j).1 ∧ rootL c0 (ω j).1 = {negL l0})

lemma card_avail (hc0 : IsCl Finset.univ 3 c0) : 3 ≤ (avail c0 i ω).card + Vc c0 i ω := by
  have h1 : (c0.filter (fun l0 => ¬ availP c0 i ω l0)).card ≤ Vc c0 i ω := by
    unfold Vc
    calc (c0.filter (fun l0 => ¬ availP c0 i ω l0)).card
        ≤ ((univ.filter (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card)).biUnion
            (fun j => c0.filter (fun l0 => rootL c0 (ω j).1 \ c0 = {negL l0}))).card := by
          apply Finset.card_le_card
          intro l0 hl0
          rw [Finset.mem_filter] at hl0
          obtain ⟨hl, hna⟩ := hl0
          unfold availP at hna
          push Not at hna
          obtain ⟨j, hji, hc, he⟩ := hna
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hc⟩,
            Finset.mem_filter.mpr ⟨hl, he⟩⟩
      _ ≤ ∑ j ∈ univ.filter (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card),
            (c0.filter (fun l0 => rootL c0 (ω j).1 \ c0 = {negL l0})).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ univ.filter (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card), 1 := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.card_le_one.mpr
          intro a ha b hb
          rw [Finset.mem_filter] at ha hb
          have : ({negL a} : Finset (Lit n)) = {negL b} := ha.2.symm.trans hb.2
          exact negL_inj (Finset.singleton_injective this)
      _ = _ := by simp
  have h2 := Finset.card_filter_add_card_filter_not (s := c0) (availP c0 i ω)
  have h3 := hc0.1
  unfold avail
  omega

lemma flip_kill (hc0 : IsCl Finset.univ 3 c0) (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) (m : ℕ)
    (hA : Aev c0 i (Fm c0 ω κ θ) m) {l0 : Lit n} (hl0 : l0 ∈ avail c0 i ω) :
    killEv c0 (Sset c0 i ω κ m) (testIdx c0 i ω m l0) θ := by
  by_contra hk
  unfold killEv at hk
  push Not at hk
  obtain ⟨z, hz, hzt⟩ := hk
  rw [Sset_eq c0 i ω hc0 κ θ m, Finset.mem_filter] at hz
  obtain ⟨hzs, hz0⟩ := hz
  obtain ⟨hl0c, hav⟩ := Finset.mem_filter.mp hl0
  obtain ⟨x, σ⟩ := l0
  have hx : x ∈ vars c0 := mem_vars.mpr ⟨σ, hl0c⟩
  have hzx : z x ≠ σ := fun h => hz0 ⟨(x, σ), hl0c, h⟩
  have hneg : (x, !σ) ∉ c0 := by
    intro h
    have := (isCl_iff.mp hc0).2.1 (Finset.mem_coe.mpr h) (Finset.mem_coe.mpr hl0c) rfl
    simp at this
  have hsat0 : LSat c0 (Function.update z x σ) := ⟨(x, σ), hl0c, by simp⟩
  have hz'sol : Function.update z x σ ∈ solSkip i (Fm c0 ω κ θ) m := by
    rw [solSkip, Finset.mem_filter] at hzs ⊢
    refine ⟨Finset.mem_univ _, fun j hj hji => ?_⟩
    obtain ⟨l, hl, hzl⟩ := hzs.2 j hj hji
    have keep : ∀ l' : Lit n, l' ∈ Fm c0 ω κ θ j → z l'.1 = l'.2 → l'.1 ≠ x →
        LSat (Fm c0 ω κ θ j) (Function.update z x σ) :=
      fun l' hl' h1 h2 => ⟨l', hl', by rw [Function.update_of_ne h2]; exact h1⟩
    by_cases hlx : l.1 = x
    · have hl_eq : l = (x, !σ) := by
        obtain ⟨v, b⟩ := l
        simp only at hlx hzl
        subst hlx
        have : b = !σ := by
          rw [← hzl]; revert hzx; cases z v <;> cases σ <;> simp
        rw [this]
      subst hl_eq
      by_cases h1 : isOrd c0 (ω j).1
      · have hF : Fm c0 ω κ θ j = (κ j).1 := by simp only [Fm, phi, if_pos h1]
        rw [hF] at hl
        exact absurd hx (mem_Uset.mp ((isCl_iff.mp (κ j).2).2.2 _ hl))
      by_cases h2 : isTst c0 (ω j).1
      · have hF : Fm c0 ω κ θ j = rootL c0 (ω j).1 ∪ (θ j).1 := by
          simp only [Fm, phi, if_neg h1, if_pos h2]
        rw [hF] at hl
        rcases Finset.mem_union.mp hl with hl | hl
        · obtain ⟨l1, hl1⟩ := Finset.card_eq_one.mp h2.1
          have hr : rootL c0 (ω j).1 = {negL (x, σ)} := by
            rw [hl1] at hl ⊢
            rw [← Finset.mem_singleton.mp hl]; rfl
          have hjt : j ∈ testIdx c0 i ω m (x, σ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hji, h2, hr⟩
          obtain ⟨l', hl', hzl'⟩ := hzt j hjt
          refine keep l' (hF ▸ Finset.mem_union_right _ hl') hzl' ?_
          intro h
          exact mem_Uset.mp ((isCl_iff.mp (θ j).2).2.2 _ hl') (h ▸ hx)
        · exact absurd hx (mem_Uset.mp ((isCl_iff.mp (θ j).2).2.2 _ hl))
      · have hF : Fm c0 ω κ θ j = (ω j).1 := by
          simp only [Fm, phi, if_neg h1, if_neg h2]
        rw [hF] at hl
        by_cases hex : ∃ l'' ∈ (ω j).1, l'' ≠ (x, !σ) ∧ z l''.1 = l''.2
        · obtain ⟨l'', hl'', hne, hzl''⟩ := hex
          refine keep l'' (hF ▸ hl'') hzl'' ?_
          intro h
          apply hne
          obtain ⟨v, b⟩ := l''
          simp only at h hzl''
          subst h
          have : b = !σ := by
            rw [← hzl'']; revert hzx; cases z v <;> cases σ <;> simp
          rw [this]
        · push Not at hex
          have htr : rootL c0 (ω j).1 \ c0 = {negL (x, σ)} := by
            ext l''
            simp only [Finset.mem_sdiff, mem_rootL, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hc, hv⟩, hn⟩
              by_contra hne
              exact hex l'' hc hne (root_true hc0 hz0 hv hn)
            · intro h
              rw [h]
              exact ⟨⟨hl, hx⟩, hneg⟩
          have hmem : (x, !σ) ∈ rootL c0 (ω j).1 := mem_rootL.mpr ⟨hl, hx⟩
          have hcard : 2 ≤ (rootL c0 (ω j).1).card := by
            by_contra hlt
            have hpos : 0 < (rootL c0 (ω j).1).card := Finset.card_pos.mpr ⟨_, hmem⟩
            have h1c : (rootL c0 (ω j).1).card = 1 := by omega
            obtain ⟨l1, hl1⟩ := Finset.card_eq_one.mp h1c
            apply h2
            refine ⟨h1c, ?_⟩
            rw [hl1] at hmem ⊢
            rw [← Finset.mem_singleton.mp hmem, Finset.disjoint_singleton_left]
            exact hneg
          exact absurd htr (hav j hji hcard)
    · exact keep l hl hzl hlx
  exact hA.2 _ hz'sol hsat0

lemma card_testIdx_le (m : ℕ) (l0 : Lit n) : (testIdx c0 i ω m l0).card ≤ dpar c0 i ω := by
  refine le_trans (Finset.card_le_card ?_) (le_max_right 1 (Zc c0 i ω))
  intro j hj
  rw [testIdx, Finset.mem_filter] at hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2.1, not_isOrd_of_isTst hj.2.2.2.1⟩

/-- Root-test bound (Lemma 3.2), conditional on all ordinary contents. -/
theorem test_bound (hc0 : IsCl Finset.univ 3 c0) [Nonempty (K2 c0)] (κ : Fin L → K3 c0) (m : ℕ) :
    avg (fun θ : Fin L → K2 c0 => if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0)
      ≤ if Sset c0 i ω κ m = ∅ then 0
        else (q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m)) ^ (avail c0 i ω).card := by
  by_cases hE : Sset c0 i ω κ m = ∅
  · rw [if_pos hE]
    apply le_of_eq
    have : ∀ θ : Fin L → K2 c0, (if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0) = 0 := by
      intro θ
      apply if_neg
      intro hA
      have := Aev_Sset_nonempty c0 i ω hc0 κ θ m hA
      rw [hE] at this
      simp at this
    simp only [this]
    simp [avg]
  · rw [if_neg hE]
    calc avg (fun θ : Fin L → K2 c0 => if Aev c0 i (Fm c0 ω κ θ) m then (1 : ℝ) else 0)
        ≤ avg (fun θ : Fin L → K2 c0 => ∏ l0 ∈ avail c0 i ω,
            (if killEv c0 (Sset c0 i ω κ m) (testIdx c0 i ω m l0) θ then (1 : ℝ) else 0)) := by
          apply avg_mono
          intro θ
          by_cases hA : Aev c0 i (Fm c0 ω κ θ) m
          · rw [if_pos hA, Finset.prod_eq_one]
            intro l0 hl0
            rw [if_pos (flip_kill c0 i ω hc0 κ θ m hA hl0)]
          · rw [if_neg hA]
            exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = ∏ l0 ∈ avail c0 i ω, avg (fun θ : Fin L → K2 c0 =>
            (if killEv c0 (Sset c0 i ω κ m) (testIdx c0 i ω m l0) θ then (1 : ℝ) else 0)) := by
          apply avg_prod_of_indepC (avail c0 i ω) (fun l0 => testIdx c0 i ω m l0)
          · intro a _ b _ hab
            rw [Finset.disjoint_left]
            intro j hja hjb
            rw [testIdx, Finset.mem_filter] at hja hjb
            exact hab (negL_inj (Finset.singleton_injective (hja.2.2.2.2.symm.trans hjb.2.2.2.2)))
          · intro l0 _ j hj θ t
            have e : ∀ j' ∈ testIdx c0 i ω m l0, Function.update θ j t j' = θ j' :=
              fun j' hj' => Function.update_of_ne (fun (e : j' = j) => hj (e ▸ hj')) _ _
            have : killEv c0 (Sset c0 i ω κ m) (testIdx c0 i ω m l0) (Function.update θ j t)
                ↔ killEv c0 (Sset c0 i ω κ m) (testIdx c0 i ω m l0) θ :=
              forall₂_congr fun z hz => exists_congr fun j' =>
                and_congr_right fun hj' => by rw [e j' hj']
            simp only [this]
      _ ≤ ∏ l0 ∈ avail c0 i ω, q (Uset c0) (dpar c0 i ω) (Sset c0 i ω κ m) := by
          exact Finset.prod_le_prod₀
            (fun l0 _ => avg_nonneg fun θ => by split_ifs <;> norm_num)
            (fun l0 _ => (kill_prob c0 _ _).trans (q_mono _ (card_testIdx_le c0 i ω m l0) _))
      _ = _ := by rw [Finset.prod_const]

end model

end

end F235
