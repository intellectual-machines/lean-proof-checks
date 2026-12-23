import F235.Potential

/-!
# Exposure relative to a root clause and the resampling involution

For a fixed root clause `c0`, a clause is *ordinary* if it meets no root variable and a
*test* clause if it meets exactly one root, with a literal true under the root assignment
falsifying `c0`.  Swapping the hidden content of ordinary / test clauses with fresh
independent clauses on the non-root variables is an involution of the product space.
This replaces conditioning on the exposure σ-field of the paper (Section 3.1).
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

variable {n : ℕ}

lemma isCl_iff {U : Finset (Fin n)} {k : ℕ} {c : Finset (Lit n)} :
    IsCl U k c ↔ c.card = k ∧ Set.InjOn Prod.fst (c : Set (Lit n)) ∧ ∀ l ∈ c, l.1 ∈ U := by
  constructor
  · intro h
    exact ⟨h.1, h.injOn, fun l hl => h.2.2 (Finset.mem_image_of_mem _ hl)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [vars, Finset.card_image_of_injOn h2, h1]
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      exact h3 l hl

/-- All proper 3-clauses on `n` variables. -/
abbrev C3 (n : ℕ) := Cl (Finset.univ : Finset (Fin n)) 3

section root
variable (c0 : Finset (Lit n))

/-- Non-root variables. -/
def Uset : Finset (Fin n) := (vars c0)ᶜ

abbrev K3 := Cl (Uset c0) 3
abbrev K2 := Cl (Uset c0) 2

def rootL (c : Finset (Lit n)) : Finset (Lit n) := c.filter (fun l => l.1 ∈ vars c0)
def freeL (c : Finset (Lit n)) : Finset (Lit n) := c.filter (fun l => l.1 ∉ vars c0)

def isOrd (c : Finset (Lit n)) : Prop := rootL c0 c = ∅
def isTst (c : Finset (Lit n)) : Prop := (rootL c0 c).card = 1 ∧ Disjoint (rootL c0 c) c0

variable {c0}

lemma mem_rootL {c : Finset (Lit n)} {l : Lit n} : l ∈ rootL c0 c ↔ l ∈ c ∧ l.1 ∈ vars c0 := by
  simp [rootL]

lemma mem_freeL {c : Finset (Lit n)} {l : Lit n} : l ∈ freeL c0 c ↔ l ∈ c ∧ l.1 ∉ vars c0 := by
  simp [freeL]

lemma mem_Uset {v : Fin n} : v ∈ Uset c0 ↔ v ∉ vars c0 := by simp [Uset]

lemma rootL_union_freeL (c : Finset (Lit n)) : rootL c0 c ∪ freeL c0 c = c := by
  ext l; simp only [Finset.mem_union, mem_rootL, mem_freeL]; tauto

lemma rootL_subset (c : Finset (Lit n)) : rootL c0 c ⊆ c := Finset.filter_subset _ _

lemma rootL_of_isCl {k : ℕ} {c : Finset (Lit n)} (h : IsCl (Uset c0) k c) : rootL c0 c = ∅ := by
  rw [rootL, Finset.filter_eq_empty_iff]
  intro l hl
  exact mem_Uset.mp ((isCl_iff.mp h).2.2 l hl)

lemma freeL_of_isCl {k : ℕ} {c : Finset (Lit n)} (h : IsCl (Uset c0) k c) : freeL c0 c = c := by
  rw [freeL, Finset.filter_eq_self]
  intro l hl
  exact mem_Uset.mp ((isCl_iff.mp h).2.2 l hl)

lemma isCl_univ {U : Finset (Fin n)} {k : ℕ} {c : Finset (Lit n)} (h : IsCl U k c) :
    IsCl Finset.univ k c := ⟨h.1, h.2.1, Finset.subset_univ _⟩

lemma isCl_of_isOrd {c : Finset (Lit n)} (h : IsCl Finset.univ 3 c) (ho : isOrd c0 c) :
    IsCl (Uset c0) 3 c := by
  rw [isCl_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun l hl => mem_Uset.mpr fun hv => ?_⟩
  have : l ∈ rootL c0 c := mem_rootL.mpr ⟨hl, hv⟩
  rw [isOrd] at ho
  rw [ho] at this
  exact absurd this (Finset.notMem_empty _)

lemma isCl_freeL {c : Finset (Lit n)} (h : IsCl Finset.univ 3 c) (ht : isTst c0 c) :
    IsCl (Uset c0) 2 (freeL c0 c) := by
  rw [isCl_iff] at h ⊢
  refine ⟨?_, h.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),
    fun l hl => mem_Uset.mpr (mem_freeL.mp hl).2⟩
  have := Finset.card_filter_add_card_filter_not (s := c) (fun l => l.1 ∈ vars c0)
  have h1 : (rootL c0 c).card = 1 := ht.1
  have h3 := h.1
  unfold rootL at h1
  unfold freeL
  omega

lemma isCl_root_union {c t : Finset (Lit n)} (ht : isTst c0 c) (h2 : IsCl (Uset c0) 2 t) :
    IsCl Finset.univ 3 (rootL c0 c ∪ t) := by
  rw [isCl_iff] at h2 ⊢
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp ht.1
  have hl1 : l.1 ∈ vars c0 := (mem_rootL.mp (hl ▸ Finset.mem_singleton_self l)).2
  have hdisj : Disjoint (rootL c0 c) t := by
    rw [hl, Finset.disjoint_singleton_left]
    intro hlt
    exact mem_Uset.mp (h2.2.2 l hlt) hl1
  refine ⟨?_, ?_, fun _ _ => Finset.mem_univ _⟩
  · rw [Finset.card_union_of_disjoint hdisj, ht.1, h2.1]
  · rw [hl]
    intro a ha b hb hab
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (hab ▸ hl1) (mem_Uset.mp (h2.2.2 b hb))
    · exact absurd (hab.symm ▸ hl1) (mem_Uset.mp (h2.2.2 a ha))
    · exact h2.2.1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab

lemma rootL_root_union {c t : Finset (Lit n)} (h2 : IsCl (Uset c0) 2 t) :
    rootL c0 (rootL c0 c ∪ t) = rootL c0 c := by
  ext l
  simp only [mem_rootL, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hv⟩
    · exact h
    · exact absurd hv (mem_Uset.mp ((isCl_iff.mp h2).2.2 l h))
  · intro h; exact ⟨Or.inl h, h.2⟩

lemma freeL_root_union {c t : Finset (Lit n)} (h2 : IsCl (Uset c0) 2 t) :
    freeL c0 (rootL c0 c ∪ t) = t := by
  ext l
  simp only [mem_freeL, mem_rootL, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hv⟩
    · exact absurd h.2 hv
    · exact h
  · intro h; exact ⟨Or.inr h, mem_Uset.mp ((isCl_iff.mp h2).2.2 l h)⟩

lemma not_isOrd_of_isTst {c : Finset (Lit n)} (ht : isTst c0 c) : ¬ isOrd c0 c := by
  intro ho
  rw [isOrd] at ho
  have := ht.1
  rw [ho] at this
  simp at this

variable (c0)

/-- First component of the swap: the resampled clause. -/
def phi (c k t : Finset (Lit n)) : Finset (Lit n) :=
  if isOrd c0 c then k else if isTst c0 c then rootL c0 c ∪ t else c

def psi3 (c k : Finset (Lit n)) : Finset (Lit n) := if isOrd c0 c then c else k

def psi2 (c t : Finset (Lit n)) : Finset (Lit n) :=
  if isOrd c0 c then t else if isTst c0 c then freeL c0 c else t

variable {c0}

lemma phi_isCl {c k t : Finset (Lit n)} (hc : IsCl Finset.univ 3 c) (hk : IsCl (Uset c0) 3 k)
    (ht : IsCl (Uset c0) 2 t) : IsCl Finset.univ 3 (phi c0 c k t) := by
  unfold phi
  split_ifs with h1 h2
  · exact isCl_univ hk
  · exact isCl_root_union h2 ht
  · exact hc

lemma psi3_isCl {c k : Finset (Lit n)} (hc : IsCl Finset.univ 3 c) (hk : IsCl (Uset c0) 3 k) :
    IsCl (Uset c0) 3 (psi3 c0 c k) := by
  unfold psi3
  split_ifs with h1
  · exact isCl_of_isOrd hc h1
  · exact hk

lemma psi2_isCl {c t : Finset (Lit n)} (hc : IsCl Finset.univ 3 c) (ht : IsCl (Uset c0) 2 t) :
    IsCl (Uset c0) 2 (psi2 c0 c t) := by
  unfold psi2
  split_ifs with h1 h2
  · exact ht
  · exact isCl_freeL hc h2
  · exact ht

lemma swap_inv {c k t : Finset (Lit n)} (hc : IsCl Finset.univ 3 c) (hk : IsCl (Uset c0) 3 k)
    (ht : IsCl (Uset c0) 2 t) :
    phi c0 (phi c0 c k t) (psi3 c0 c k) (psi2 c0 c t) = c ∧
    psi3 c0 (phi c0 c k t) (psi3 c0 c k) = k ∧
    psi2 c0 (phi c0 c k t) (psi2 c0 c t) = t := by
  by_cases h1 : isOrd c0 c
  · have hk' : isOrd c0 k := rootL_of_isCl hk
    simp only [phi, psi3, psi2, if_pos h1, if_pos hk', and_self]
  by_cases h2 : isTst c0 c
  · have hr : rootL c0 (rootL c0 c ∪ t) = rootL c0 c := rootL_root_union ht
    have hf : freeL c0 (rootL c0 c ∪ t) = t := freeL_root_union ht
    have h2' : isTst c0 (rootL c0 c ∪ t) := by
      unfold isTst; rw [hr]; exact h2
    have h1' : ¬ isOrd c0 (rootL c0 c ∪ t) := not_isOrd_of_isTst h2'
    simp only [phi, psi3, psi2, if_neg h1, if_pos h2, if_neg h1', if_pos h2', hr, hf,
      rootL_union_freeL, and_self]
  · simp only [phi, psi3, psi2, if_neg h1, if_neg h2, and_self]

variable (c0)

/-- The resampled clause sequence. -/
def Phi {L : ℕ} (ω : Fin L → C3 n) (κ : Fin L → K3 c0) (θ : Fin L → K2 c0) : Fin L → C3 n :=
  fun j => ⟨phi c0 (ω j).1 (κ j).1 (θ j).1, phi_isCl (ω j).2 (κ j).2 (θ j).2⟩

/-- Resampling the hidden contents preserves the uniform law. -/
theorem resample {L : ℕ} [Nonempty (K3 c0)] [Nonempty (K2 c0)] (f : (Fin L → C3 n) → ℝ) :
    avg (fun ω : Fin L → C3 n => avg fun κ : Fin L → K3 c0 => avg fun θ : Fin L → K2 c0 =>
      f (Phi c0 ω κ θ)) = avg f := by
  let σ : (Fin L → C3 n) × (Fin L → K3 c0) × (Fin L → K2 c0) →
      (Fin L → C3 n) × (Fin L → K3 c0) × (Fin L → K2 c0) := fun p =>
    (Phi c0 p.1 p.2.1 p.2.2,
      fun j => ⟨psi3 c0 (p.1 j).1 (p.2.1 j).1, psi3_isCl (p.1 j).2 (p.2.1 j).2⟩,
      fun j => ⟨psi2 c0 (p.1 j).1 (p.2.2 j).1, psi2_isCl (p.1 j).2 (p.2.2 j).2⟩)
  have hσ : Function.Involutive σ := by
    rintro ⟨ω, κ, θ⟩
    refine Prod.ext (funext fun j => Subtype.ext ?_)
      (Prod.ext (funext fun j => Subtype.ext ?_) (funext fun j => Subtype.ext ?_))
    · exact (swap_inv (ω j).2 (κ j).2 (θ j).2).1
    · exact (swap_inv (ω j).2 (κ j).2 (θ j).2).2.1
    · exact (swap_inv (ω j).2 (κ j).2 (θ j).2).2.2
  have h := avg_bij hσ.bijective
    (fun p : (Fin L → C3 n) × (Fin L → K3 c0) × (Fin L → K2 c0) => f p.1)
  rw [avg_prod, avg_prod (fun p : (Fin L → C3 n) × (Fin L → K3 c0) × (Fin L → K2 c0) => f p.1)]
    at h
  simp only [avg_const] at h
  rw [← h]
  congr 1; funext ω
  rw [avg_prod]

end root

end

end F235
