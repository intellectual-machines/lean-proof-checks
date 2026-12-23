import F235.Avg

/-!
# Clauses as literal sets

Internal encoding: a literal is a pair `(variable, sign)`; a `k`-clause on the variable
set `U` is a set of `k` literals on `k` distinct variables of `U`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n : ℕ}

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Asg (n : ℕ) := Fin n → Bool

/-- The assignment `a` satisfies the literal set `c` (as a disjunction). -/
def LSat (c : Finset (Lit n)) (a : Asg n) : Prop := ∃ l ∈ c, a l.1 = l.2

def vars (c : Finset (Lit n)) : Finset (Fin n) := c.image Prod.fst

/-- `c` is a proper `k`-clause on the variable set `U`. -/
def IsCl (U : Finset (Fin n)) (k : ℕ) (c : Finset (Lit n)) : Prop :=
  c.card = k ∧ (vars c).card = k ∧ vars c ⊆ U

abbrev Cl (U : Finset (Fin n)) (k : ℕ) := {c : Finset (Lit n) // IsCl U k c}

lemma IsCl.injOn {U : Finset (Fin n)} {k : ℕ} {c : Finset (Lit n)} (h : IsCl U k c) :
    Set.InjOn Prod.fst (c : Set (Lit n)) :=
  Finset.card_image_iff.mp (h.2.1.trans h.1.symm)

lemma mem_vars {c : Finset (Lit n)} {v : Fin n} : v ∈ vars c ↔ ∃ b, (v, b) ∈ c := by
  simp [vars]

lemma pos_iff {c : Finset (Lit n)} (hinj : Set.InjOn Prod.fst (c : Set (Lit n)))
    {v : Fin n} {b : Bool} (h : (v, b) ∈ c) :
    v ∈ (c.filter (fun l => l.2 = true)).image Prod.fst ↔ b = true := by
  constructor
  · intro hv
    obtain ⟨⟨v', b'⟩, hl, hv'⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_filter] at hl
    simp only at hv' hl
    subst hv'
    have := hinj (Finset.mem_coe.mpr hl.1) (Finset.mem_coe.mpr h) rfl
    exact (Prod.mk.inj this).2 ▸ hl.2
  · intro hb
    exact Finset.mem_image.mpr ⟨(v, b), Finset.mem_filter.mpr ⟨h, hb⟩, rfl⟩

lemma card_fiber (U : Finset (Fin n)) (k : ℕ) (s : Finset (Fin n)) (hs : s ∈ U.powersetCard k) :
    ((univ.filter (IsCl U k)).filter (fun c => vars c = s)).card = 2 ^ k := by
  obtain ⟨hsU, hsk⟩ := Finset.mem_powersetCard.mp hs
  rw [← hsk, ← Finset.card_powerset]
  have hv : ∀ p : Finset (Fin n), vars (s.image (fun v => (v, decide (v ∈ p)))) = s := by
    intro p
    simp [vars, Finset.image_image, Function.comp_def]
  refine Finset.card_nbij' (fun c => (c.filter (fun l => l.2 = true)).image Prod.fst)
      (fun p => s.image (fun v => (v, decide (v ∈ p)))) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hc
    rw [Finset.mem_coe, Finset.mem_powerset, ← hc.2]
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hv p⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1)]
    · rw [hv p]
    · rw [hv p]; exact hsU
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hc
    obtain ⟨⟨-, hcl⟩, hcs⟩ := hc
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨v', hv', rfl, hb⟩
      rw [← hcs, mem_vars] at hv'
      obtain ⟨b', hb'⟩ := hv'
      have := pos_iff hcl.injOn hb'
      have : b' = b := by
        rw [← hb]
        cases b' <;> simp_all
      rw [← this]; exact hb'
    · intro hl
      refine ⟨v, ?_, rfl, ?_⟩
      · rw [← hcs, mem_vars]; exact ⟨b, hl⟩
      · have := pos_iff hcl.injOn hl
        cases b <;> simp_all
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_powerset] at hp
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨l, ⟨⟨v', hv', rfl⟩, hl2⟩, rfl⟩
      simpa using hl2
    · intro hvp
      exact ⟨(v, true), ⟨⟨v, hp hvp, by simp [hvp]⟩, rfl⟩, rfl⟩

lemma card_Cl (U : Finset (Fin n)) (k : ℕ) :
    Fintype.card (Cl U k) = 2 ^ k * U.card.choose k := by
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := vars) (t := U.powersetCard k)]
  · rw [Finset.sum_congr rfl (fun s hs => card_fiber U k s hs)]
    simp [Finset.card_powersetCard, mul_comm]
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨hc.2.2.2, hc.2.2.1⟩

lemma Cl_nonempty {U : Finset (Fin n)} {k : ℕ} (h : k ≤ U.card) : Nonempty (Cl U k) := by
  rw [← Fintype.card_pos_iff, card_Cl]
  exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.choose_pos h)

/-- Restriction of an assignment set to the assignments satisfying `c`. -/
def restr (S : Finset (Asg n)) (c : Finset (Lit n)) : Finset (Asg n) :=
  S.filter (fun a => LSat c a)

lemma restr_subset (S : Finset (Asg n)) (c : Finset (Lit n)) : restr S c ⊆ S :=
  Finset.filter_subset _ _

lemma restr_comm (S : Finset (Asg n)) (c c' : Finset (Lit n)) :
    restr (restr S c) c' = restr (restr S c') c := by
  ext a; simp only [restr, Finset.mem_filter]; tauto

lemma restr_mono {S S' : Finset (Asg n)} (h : S ⊆ S') (c : Finset (Lit n)) :
    restr S c ⊆ restr S' c := Finset.filter_subset_filter _ h

lemma restr_empty (c : Finset (Lit n)) : restr (∅ : Finset (Asg n)) c = ∅ :=
  Finset.filter_empty _

/-- Literals on `U` that are false under every assignment in `S`. -/
def dead (U : Finset (Fin n)) (S : Finset (Asg n)) : Finset (Lit n) :=
  univ.filter (fun l => l.1 ∈ U ∧ ∀ z ∈ S, z l.1 ≠ l.2)

lemma dead_injOn (U : Finset (Fin n)) {S : Finset (Asg n)} (hS : S.Nonempty) :
    Set.InjOn Prod.fst (dead U S : Set (Lit n)) := by
  rintro ⟨v, b⟩ h1 ⟨v', b'⟩ h2 hvv
  simp only at hvv
  subst hvv
  obtain ⟨z, hz⟩ := hS
  simp only [dead, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
  have a1 := h1.2 z hz
  have a2 := h2.2 z hz
  have : b = b' := by
    cases b <;> cases b' <;> cases hzv : z v <;> simp_all
  rw [this]

lemma card_dead_le (U : Finset (Fin n)) {S : Finset (Asg n)} (hS : S.Nonempty) :
    (dead U S).card ≤ U.card := by
  rw [← Finset.card_image_of_injOn (dead_injOn U hS)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
  simp only [dead, Finset.mem_filter] at hl
  exact hl.2.1

lemma restr_eq_empty_iff {U : Finset (Fin n)} {k : ℕ} {c : Finset (Lit n)} (hc : IsCl U k c)
    (S : Finset (Asg n)) : restr S c = ∅ ↔ c ⊆ dead U S := by
  rw [restr, Finset.filter_eq_empty_iff]
  simp only [LSat, not_exists, not_and]
  constructor
  · intro h l hl
    simp only [dead, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc.2.2 (Finset.mem_image_of_mem _ hl), fun z hz => h hz l hl⟩
  · intro h z hz l hl
    have := h hl
    simp only [dead, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 z hz

lemma card_killers (U : Finset (Fin n)) (k : ℕ) {S : Finset (Asg n)} (hS : S.Nonempty) :
    (univ.filter (fun c : Cl U k => restr S c.1 = ∅)).card = (dead U S).card.choose k := by
  rw [← Finset.card_powersetCard, ← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨c', h, rfl⟩
    exact ⟨(restr_eq_empty_iff c'.2 S).mp h, c'.2.1⟩
  · rintro ⟨hsub, hk⟩
    have hinj : Set.InjOn Prod.fst (c : Set (Lit n)) :=
      (dead_injOn U hS).mono (Finset.coe_subset.mpr hsub)
    have hcl : IsCl U k c := by
      refine ⟨hk, ?_, ?_⟩
      · rw [vars, Finset.card_image_of_injOn hinj, hk]
      · intro v hv
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
        have := hsub hl
        simp only [dead, Finset.mem_filter] at this
        exact this.2.1
    exact ⟨⟨c, hcl⟩, (restr_eq_empty_iff hcl S).mpr hsub, rfl⟩

end

end F235
