import F235.Moments
import F235.Defs
import F235.Upstream

/-!
# Linear variance of the capped random 3-SAT hitting time: assembly
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n L : ℕ}

/-- Assignments satisfying the first `m` clauses. -/
def sol (F : Fin L → Finset (Lit n)) (m : ℕ) : Finset (Asg n) :=
  univ.filter (fun a => ∀ j : Fin L, j.1 < m → LSat (F j) a)

/-- Capped hitting time, as the number of satisfiable proper prefixes. -/
def Tn (F : Fin L → Finset (Lit n)) : ℕ :=
  (univ.filter (fun m : Fin L => (sol F m.1).Nonempty)).card

/-- Capped hitting time with the clause at index `i` omitted. -/
def Ti (i : Fin L) (F : Fin L → Finset (Lit n)) : ℕ :=
  (univ.filter (fun m : Fin L => (solSkip i F m.1).Nonempty)).card

def lits (ω : Fin L → C3 n) : Fin L → Finset (Lit n) := fun j => (ω j).1

lemma solSkip_update (i : Fin L) (ω : Fin L → C3 n) (c : C3 n) (m : ℕ) :
    solSkip i (lits (Function.update ω i c)) m = solSkip i (lits ω) m := by
  unfold solSkip
  apply Finset.filter_congr
  intro a _
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hji => ?_
  simp only [lits, Function.update_of_ne hji]

lemma Ti_update (i : Fin L) (ω : Fin L → C3 n) (c : C3 n) :
    Ti i (lits (Function.update ω i c)) = Ti i (lits ω) := by
  unfold Ti
  simp only [solSkip_update]

lemma sol_update (i : Fin L) (ω : Fin L → C3 n) (c : C3 n) (m : ℕ) :
    sol (lits (Function.update ω i c)) m
      = (solSkip i (lits ω) m).filter (fun a => i.1 < m → LSat c.1 a) := by
  ext a
  simp only [sol, solSkip, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j hj hji => ?_, fun him => ?_⟩
    · have := h j hj
      simpa only [lits, Function.update_of_ne hji] using this
    · have := h i him
      simpa only [lits, Function.update_self] using this
  · rintro ⟨h1, h2⟩ j hj
    by_cases hji : j = i
    · subst hji
      simpa only [lits, Function.update_self] using h2 hj
    · simpa only [lits, Function.update_of_ne hji] using h1 j hj hji

lemma Ti_eq (i : Fin L) (ω : Fin L → C3 n) (c : C3 n) :
    Ti i (lits ω) = Tn (lits (Function.update ω i c)) + Dn c.1 i (lits ω) := by
  unfold Ti Tn Dn
  rw [← Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun m : Fin L => (solSkip i (lits ω) m.1).Nonempty))
    (fun m : Fin L => (sol (lits (Function.update ω i c)) m.1).Nonempty)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 2
  · apply Finset.filter_congr
    intro m _
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [sol_update] at h
      obtain ⟨a, ha⟩ := h
      exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  · apply Finset.filter_congr
    intro m _
    rw [sol_update]
    constructor
    · rintro ⟨hP, hQ⟩
      by_cases him : i.1 < m.1
      · exact ⟨him, hP, fun a ha hs => hQ ⟨a, Finset.mem_filter.mpr ⟨ha, fun _ => hs⟩⟩⟩
      · exfalso
        obtain ⟨a, ha⟩ := hP
        exact hQ ⟨a, Finset.mem_filter.mpr ⟨ha, fun h => absurd h him⟩⟩
    · rintro ⟨him, hP, h⟩
      refine ⟨hP, ?_⟩
      rintro ⟨a, ha⟩
      rw [Finset.mem_filter] at ha
      exact h a ha.1 (ha.2 him)

lemma Cmom_nonneg : 0 ≤ Cmom := by unfold Cmom; positivity

/-- The variance bound in the internal encoding. -/
theorem var_internal (hn : 6 ≤ n) (hL : L = 10 * n) :
    avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ) ^ 2)
      - avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ)) ^ 2 ≤ L * Cmom := by
  have : Nonempty (C3 n) := Cl_nonempty (by simp; omega)
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hL10 : (L : ℝ) ≤ 10 * n := by rw [hL]; push_cast; exact le_rfl
  have ES := efron_stein_omit (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ))
    (fun i ω => ((Ti i (lits ω) : ℕ) : ℝ))
    (fun i ω c => by simp only [Ti_update])
  refine le_trans ES ?_
  have hi : ∀ i : Fin L, avg (fun ω : Fin L → C3 n =>
      (((Tn (lits ω) : ℕ) : ℝ) - ((Ti i (lits ω) : ℕ) : ℝ)) ^ 2) ≤ Cmom := by
    intro i
    rw [← avg_cavg i]
    have h1 : cavg i (fun ω : Fin L → C3 n =>
        (((Tn (lits ω) : ℕ) : ℝ) - ((Ti i (lits ω) : ℕ) : ℝ)) ^ 2)
        = fun ω => avg (fun c : C3 n => ((Dn c.1 i (lits ω) : ℕ) : ℝ) ^ 2) := by
      funext ω
      unfold cavg
      congr 1; funext c
      show (((Tn (lits (Function.update ω i c)) : ℕ) : ℝ)
        - ((Ti i (lits (Function.update ω i c)) : ℕ) : ℝ)) ^ 2 = _
      rw [Ti_update, Ti_eq i ω c]
      push_cast; ring
    rw [h1, avg_comm]
    apply avg_le_of_le Cmom_nonneg
    intro c
    have hc0 : IsCl Finset.univ 3 c.1 := c.2
    have hUc : (Uset c.1).card = n - 3 := by
      unfold Uset; rw [Finset.card_compl, Fintype.card_fin, hc0.2.1]
    have hU : 3 ≤ (Uset c.1).card := by omega
    have : Nonempty (K3 c.1) := Cl_nonempty hU
    have : Nonempty (K2 c.1) := Cl_nonempty (by omega)
    have hL3 : (L : ℝ) ≤ 3 * ((Uset c.1).card : ℝ) ^ 3 := by
      rw [hUc, Nat.cast_sub (by omega)]
      push_cast
      have hu : (3 : ℝ) ≤ (n : ℝ) - 3 := by linarith
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3)
        (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) - 3) ^ 2 - 9)
      nlinarith
    rw [← resample c.1 (fun ω : Fin L → C3 n => ((Dn c.1 i (lits ω) : ℕ) : ℝ) ^ 2)]
    refine le_trans (avg_mono fun ω => ?_) (moments c.1 hc0 hn i hL10)
    exact model_bound c.1 i ω hc0 hU hL3
  calc ∑ i : Fin L, avg (fun ω : Fin L → C3 n =>
        (((Tn (lits ω) : ℕ) : ℝ) - ((Ti i (lits ω) : ℕ) : ℝ)) ^ 2)
      ≤ ∑ _i : Fin L, Cmom := Finset.sum_le_sum fun i _ => hi i
    _ = L * Cmom := by simp

/-! ### Transfer from the statement encoding -/

/-- The underlying sigma type of `Clause n`. -/
abbrev RawClause (n : ℕ) := (s : {s : Finset (Fin n) // s.card = 3}) × (s.1 → Bool)

/-- Literal set of a clause in the statement encoding. -/
def litSet (c : RawClause n) : Finset (Lit n) :=
  c.1.1.attach.image (fun v : {x // x ∈ c.1.1} => (v.1, c.2 v))

lemma vars_litSet (c : RawClause n) : vars (litSet c) = c.1.1 := by
  unfold vars litSet
  rw [Finset.image_image]
  exact Finset.attach_image_val

lemma litSet_isCl (c : RawClause n) : IsCl Finset.univ 3 (litSet c) := by
  refine ⟨?_, ?_, Finset.subset_univ _⟩
  · unfold litSet
    rw [Finset.card_image_of_injective, Finset.card_attach, c.1.2]
    intro v v' h
    exact Subtype.ext (Prod.mk.inj h).1
  · rw [vars_litSet, c.1.2]

def toLC (c : RawClause n) : C3 n := ⟨litSet c, litSet_isCl c⟩

lemma lsat_litSet (c : RawClause n) (a : Asg n) :
    (∃ v : c.1.1, a v = c.2 v) ↔ LSat (litSet c) a := by
  unfold LSat litSet
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v.1, c.2 v), Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩, hv⟩
  · rintro ⟨l, hl, hla⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨v, hla⟩

lemma toLC_injective : Function.Injective (toLC : RawClause n → C3 n) := by
  rintro ⟨⟨s, hs⟩, σ⟩ ⟨⟨s', hs'⟩, σ'⟩ h
  have h1 : litSet (⟨⟨s, hs⟩, σ⟩ : RawClause n) = litSet (⟨⟨s', hs'⟩, σ'⟩ : RawClause n) :=
    congrArg Subtype.val h
  have h2 : s = s' := by
    have := congrArg vars h1
    rwa [vars_litSet, vars_litSet] at this
  subst h2
  have h3 : σ = σ' := by
    funext v
    have hm : (v.1, σ v) ∈ litSet (⟨⟨s, hs⟩, σ⟩ : RawClause n) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩
    rw [h1] at hm
    obtain ⟨v', -, hv'⟩ := Finset.mem_image.mp hm
    have e1 : v' = v := Subtype.ext (Prod.mk.inj hv').1
    rw [← (Prod.mk.inj hv').2, e1]
  subst h3
  rfl

lemma toLC_surjective : Function.Surjective (toLC : RawClause n → C3 n) := by
  rintro ⟨l, hl⟩
  refine ⟨(⟨⟨vars l, hl.2.1⟩, fun v => decide ((v.1, true) ∈ l)⟩ : RawClause n), ?_⟩
  apply Subtype.ext
  show litSet _ = l
  have hinj := hl.injOn
  have key : ∀ (v : Fin n) (b : Bool), (v, b) ∈ l → decide ((v, true) ∈ l) = b := by
    intro v b hb
    cases b
    · have : (v, true) ∉ l := by
        intro ht
        have := hinj (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr hb) rfl
        simp at this
      simp [this]
    · simp [hb]
  ext ⟨v, b⟩
  unfold litSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨v', hv'⟩, -, heq⟩
    obtain ⟨b', hb'⟩ := mem_vars.mp hv'
    have e := Prod.mk.inj heq
    simp only at e
    rw [← e.1, ← e.2, key v' b' hb']
    exact hb'
  · intro h
    exact ⟨⟨v, mem_vars.mpr ⟨b, h⟩⟩, Finset.mem_attach _ _, by
      show ((v, decide ((v, true) ∈ l)) : Lit n) = (v, b)
      rw [key v b h]⟩

/-- The statement encoding and the internal encoding are in bijection. -/
def clauseEquiv (n : ℕ) : Clause n ≃ C3 n :=
  (Equiv.ofBijective (toLC : RawClause n → C3 n) ⟨toLC_injective, toLC_surjective⟩ :
    RawClause n ≃ C3 n)

def streamEquiv (n L : ℕ) : (Fin L → Clause n) ≃ (Fin L → C3 n) :=
  Equiv.piCongrRight (fun _ => clauseEquiv n)

lemma sInf_eq_card (P : ℕ → Prop) (hP : ∀ m m', m ≤ m' → P m' → P m) (L : ℕ) :
    sInf ({m : ℕ | ¬ P m} ∪ {L}) = (univ.filter (fun m : Fin L => P m.1)).card := by
  set t := sInf ({m : ℕ | ¬ P m} ∪ {L}) with ht
  have hne : ({m : ℕ | ¬ P m} ∪ {L}).Nonempty := ⟨L, Or.inr rfl⟩
  have htL : t ≤ L := Nat.sInf_le (Or.inr rfl)
  have hmem : t ∈ {m : ℕ | ¬ P m} ∪ {L} := Nat.sInf_mem hne
  have hiff : ∀ m : Fin L, P m.1 ↔ m.1 < t := by
    intro m
    constructor
    · intro hPm
      by_contra hge
      have hge' : t ≤ m.1 := Nat.le_of_not_lt hge
      rcases hmem with h | h
      · exact h (hP t m.1 hge' hPm)
      · have : t = L := h
        have := m.2
        omega
    · intro hlt
      by_contra hnP
      have : t ≤ m.1 := Nat.sInf_le (Or.inl hnP)
      omega
  have : (univ.filter (fun m : Fin L => P m.1)) = univ.filter (fun m : Fin L => m.1 < t) :=
    Finset.filter_congr fun m _ => hiff m
  rw [this, ← Finset.card_image_of_injective _ Fin.val_injective]
  have : (univ.filter (fun m : Fin L => m.1 < t)).image Fin.val = Finset.range t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨m, hm, rfl⟩; exact hm
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx htL⟩, hx, rfl⟩
  rw [this, Finset.card_range]

lemma T_eq (ω : Fin L → Clause n) : T ω = ((Tn (lits (streamEquiv n L ω)) : ℕ) : ℝ) := by
  unfold T Tn
  rw [sInf_eq_card (PrefixSAT ω)]
  · congr 2
    apply Finset.filter_congr
    intro m _
    unfold PrefixSAT sol Finset.Nonempty
    refine exists_congr fun a => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    exact lsat_litSet (ω j) a
  · rintro m m' hmm ⟨a, ha⟩
    exact ⟨a, fun j hj => ha j (lt_of_lt_of_le hj hmm)⟩

lemma variance_eq (n L : ℕ) :
    variance (T : (Fin L → Clause n) → ℝ)
      = avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ) ^ 2)
        - avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ)) ^ 2 := by
  have h1 : mean (fun ω : Fin L → Clause n => T ω ^ 2)
      = avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ) ^ 2) := by
    rw [← avg_equiv (streamEquiv n L) (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ) ^ 2)]
    simp only [T_eq]
    rfl
  have h2 : mean (T : (Fin L → Clause n) → ℝ)
      = avg (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ)) := by
    rw [← avg_equiv (streamEquiv n L) (fun ω : Fin L → C3 n => ((Tn (lits ω) : ℕ) : ℝ))]
    have : (T : (Fin L → Clause n) → ℝ)
        = fun ω => ((Tn (lits (streamEquiv n L ω)) : ℕ) : ℝ) := funext T_eq
    rw [this]
    rfl
  unfold variance
  rw [h1, h2]

/-- Linear upper bound for the variance of the capped random 3-SAT hitting time. -/
theorem main_theorem :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      variance (T : (Fin (10 * n) → Clause n) → ℝ) ≤ C * n := by
  refine ⟨600 + 10 * Cmom, fun n hn3 => ?_⟩
  rw [variance_eq]
  have hC := Cmom_nonneg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases hn : 6 ≤ n
  · have := var_internal (n := n) (L := 10 * n) hn rfl
    refine le_trans this ?_
    push_cast
    nlinarith
  · have hn5 : (n : ℝ) ≤ 5 := by
      have : n ≤ 5 := by omega
      exact_mod_cast this
    have hT : ∀ ω : Fin (10 * n) → C3 n, ((Tn (lits ω) : ℕ) : ℝ) ^ 2 ≤ (10 * (n : ℝ)) ^ 2 := by
      intro ω
      have : Tn (lits ω) ≤ 10 * n := by
        unfold Tn
        exact (Finset.card_le_univ _).trans (by simp)
      have h' : ((Tn (lits ω) : ℕ) : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast this
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
    have h1 := avg_le_of_le (by positivity) hT
    have h2 : 0 ≤ avg (fun ω : Fin (10 * n) → C3 n => ((Tn (lits ω) : ℕ) : ℝ)) ^ 2 :=
      sq_nonneg _
    nlinarith

/-! ### Removing the cap (Section 5.1 of the paper) -/

lemma mean_eq_favg {α : Type} (i1 i2 : Fintype α) (f : α → ℝ) :
    @RandomKSAT.favg α i1 f = @mean α i2 f := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

lemma T_eq_finiteTime (ω : Fin L → Clause n) :
    T ω = RandomKSAT.finiteTime (n := n) (k := 3) (L := L) ω := by
  unfold T RandomKSAT.finiteTime
  rw [sInf_eq_card (PrefixSAT ω), Finset.sum_boole]
  · rfl
  · rintro m m' hmm ⟨a, ha⟩
    exact ⟨a, fun j hj => ha j (lt_of_lt_of_le hj hmm)⟩

lemma fvariance_eq (n L : ℕ) :
    RandomKSAT.fvariance (RandomKSAT.finiteTime (n := n) (k := 3) (L := L))
      = variance (T : (Fin L → Clause n) → ℝ) := by
  have h1 : RandomKSAT.favg (fun cs : Fin L → RandomKSAT.Clause n 3 =>
      RandomKSAT.finiteTime cs ^ 2) = mean (fun ω : Fin L → Clause n => T ω ^ 2) := by
    have e : (fun cs : Fin L → RandomKSAT.Clause n 3 => RandomKSAT.finiteTime cs ^ 2)
        = fun ω : Fin L → Clause n => T ω ^ 2 :=
      funext fun ω => congrArg (fun x : ℝ => x ^ 2) (T_eq_finiteTime ω).symm
    exact (congrArg RandomKSAT.favg e).trans (mean_eq_favg _ _ _)
  have h2 : RandomKSAT.favg (RandomKSAT.finiteTime (n := n) (k := 3) (L := L))
      = mean (T : (Fin L → Clause n) → ℝ) := by
    have e : (RandomKSAT.finiteTime (n := n) (k := 3) (L := L))
        = (T : (Fin L → Clause n) → ℝ) := funext fun ω => (T_eq_finiteTime ω).symm
    exact (congrArg RandomKSAT.favg e).trans (mean_eq_favg _ _ _)
  unfold RandomKSAT.fvariance variance
  rw [h1, h2]

/-- Linear upper bound for the variance of the (uncapped) random 3-SAT hitting time, for the
infinite product measure. -/
theorem uncapped :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 3 ≤ n →
      ProbabilityTheory.variance (RandomKSAT.H : RandomKSAT.Stream n 3 → ℝ)
        (RandomKSAT.streamLaw n 3) ≤ C * n := by
  obtain ⟨C, hC⟩ := main_theorem
  have hb := RandomKSAT.bridgeC_nonneg (k := 3) (by norm_num)
  refine ⟨2 * |C| + 2 * RandomKSAT.bridgeC 3, by positivity, fun n hn => ?_⟩
  have hU : RandomKSAT.U 3 ≤ 10 := by
    unfold RandomKSAT.U
    have e : (1 - ((2 : ℝ) ^ 3)⁻¹) = 7 / 8 := by norm_num
    rw [e]
    have hpos : 0 < -Real.log (7 / 8) := by
      have := Real.log_neg (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num)
      linarith
    rw [div_le_iff₀ hpos]
    have h1 : -Real.log (7 / 8) = Real.log (8 / 7) := by
      rw [← Real.log_inv]; norm_num
    have h10 : 10 * Real.log (8 / 7) = Real.log ((8 / 7) ^ 10) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h10]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hcap : RandomKSAT.cap n 10 = 10 * n := by
    unfold RandomKSAT.cap
    have : (10 : ℝ) * n = ((10 * n : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have h1 := RandomKSAT.H_variance_le_cap (n := n) (k := 3) (by norm_num) hn hU
  have h2 : ProbabilityTheory.variance (RandomKSAT.T 10 : RandomKSAT.Stream n 3 → ℝ)
      (RandomKSAT.streamLaw n 3)
      = RandomKSAT.fvariance (RandomKSAT.finiteTime (n := n) (k := 3) (L := 10 * n)) := by
    have := RandomKSAT.cap_variance_finite (n := n) (k := 3) hn 10
    rwa [hcap] at this
  rw [h2, fvariance_eq] at h1
  have h3 := hC n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : C * n ≤ |C| * n := mul_le_mul_of_nonneg_right (le_abs_self C) hn0
  nlinarith

end

end F235
