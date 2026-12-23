import Mathlib

/-!
# Finite averages, coordinate averaging and the Efron–Stein inequality
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace F235

noncomputable section

/-- Uniform average of a real function on a finite type. -/
def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / (Fintype.card α : ℝ)

section basic
variable {α β : Type*} [Fintype α] [Fintype β]

lemma avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_mul_const (f : α → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp [avg, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, Finset.card_univ]

lemma avg_le_of_le {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ c) : avg f ≤ c := by
  rcases isEmpty_or_nonempty α with h0 | h0
  · simp [avg, hc]
  · calc avg f ≤ avg (fun _ : α => c) := avg_mono h
      _ = c := avg_const c

lemma avg_comm (f : α → β → ℝ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

lemma avg_prod (f : α × β → ℝ) : avg f = avg (fun a => avg (fun b => f (a, b))) := by
  simp only [avg, ← Finset.sum_div, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [div_div, mul_comm]

lemma avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun a => f (e a)) = avg f := by
  simp only [avg, Fintype.card_congr e]
  rw [Equiv.sum_comp e f]

lemma avg_bij {φ : α → α} (hφ : Function.Bijective φ) (f : α → ℝ) :
    avg (fun a => f (φ a)) = avg f :=
  avg_equiv (Equiv.ofBijective φ hφ) f

lemma avg_sq_le (f : α → ℝ) : avg f ^ 2 ≤ avg (fun x => f x ^ 2) := by
  rcases isEmpty_or_nonempty α with h0 | h0
  · simp [avg]
  have h : 0 ≤ avg (fun x => (f x - avg f) ^ 2) := avg_nonneg fun x => sq_nonneg _
  have e : avg (fun x => (f x - avg f) ^ 2)
      = avg (fun x => f x ^ 2) - 2 * avg f * avg f + avg f ^ 2 := by
    have : (fun x => (f x - avg f) ^ 2) = fun x => (f x ^ 2 - (2 * avg f) * f x) + avg f ^ 2 := by
      funext x; ring
    rw [this, avg_add, avg_sub, avg_const_mul, avg_const]
  nlinarith

end basic

section coord
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Average over the `i`-th coordinate. -/
def cavg (i : ι) (f : (ι → α) → ℝ) : (ι → α) → ℝ :=
  fun ω => avg fun a => f (Function.update ω i a)

/-- `f` does not depend on coordinate `i`. -/
def IndepC (f : (ι → α) → ℝ) (i : ι) : Prop := ∀ ω a, f (Function.update ω i a) = f ω

lemma avg_coord (i : ι) (F : (ι → α) → α → ℝ) :
    avg (fun ω => F ω (ω i)) = avg (fun ω => avg fun a => F (Function.update ω i a) a) := by
  classical
  let σ : (ι → α) × α → (ι → α) × α := fun p => (Function.update p.1 i p.2, p.1 i)
  have hσ : Function.Involutive σ := by
    rintro ⟨ω, a⟩
    simp [σ]
  have h1 : avg (fun p : (ι → α) × α => F p.1 (p.1 i))
      = avg (fun p : (ι → α) × α => F (Function.update p.1 i p.2) p.2) := by
    rw [← avg_bij hσ.bijective (fun p : (ι → α) × α => F p.1 (p.1 i))]
    simp [σ]
  rw [avg_prod, avg_prod] at h1
  rw [← h1]
  rcases isEmpty_or_nonempty α with h0 | h0
  · have : IsEmpty (ι → α) ∨ IsEmpty ι := by
      by_cases hι : Nonempty ι
      · left; exact ⟨fun ω => h0.elim (ω hι.some)⟩
      · right; exact not_nonempty_iff.mp hι
    rcases this with h | h
    · simp [avg]
    · exact (h.elim i)
  · simp [avg_const]

lemma avg_cavg (i : ι) (f : (ι → α) → ℝ) : avg (cavg i f) = avg f :=
  (avg_coord i (fun ω _ => f ω)).symm

lemma indepC_cavg_self (i : ι) (f : (ι → α) → ℝ) : IndepC (cavg i f) i := by
  intro ω a
  simp [cavg]

lemma indepC_cavg {i j : ι} {f : (ι → α) → ℝ} (h : IndepC f j) : IndepC (cavg i f) j := by
  intro ω a
  by_cases hij : j = i
  · subst hij; exact indepC_cavg_self _ f ω a
  · simp only [cavg]
    congr 1; funext b
    rw [Function.update_comm hij, h]

lemma cavg_mul_indep {i : ι} {g : (ι → α) → ℝ} (hg : IndepC g i) (f : (ι → α) → ℝ) :
    cavg i (fun ω => g ω * f ω) = fun ω => g ω * cavg i f ω := by
  funext ω
  simp only [cavg, hg ω, avg_const_mul]

lemma cavg_of_indep [Nonempty α] {i : ι} {f : (ι → α) → ℝ} (h : IndepC f i) : cavg i f = f := by
  funext ω
  simp only [cavg, h ω, avg_const]

lemma cavg_add (i : ι) (f g : (ι → α) → ℝ) :
    cavg i (fun ω => f ω + g ω) = fun ω => cavg i f ω + cavg i g ω := by
  funext ω; simp only [cavg, avg_add]

lemma cavg_sub (i : ι) (f g : (ι → α) → ℝ) :
    cavg i (fun ω => f ω - g ω) = fun ω => cavg i f ω - cavg i g ω := by
  funext ω; simp only [cavg, avg_sub]

lemma cavg_comm (i j : ι) (f : (ι → α) → ℝ) : cavg i (cavg j f) = cavg j (cavg i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  funext ω
  simp only [cavg]
  rw [avg_comm]
  congr 1; funext b; congr 1; funext a
  rw [Function.update_comm hij]

lemma cavg_mono (i : ι) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) (ω : ι → α) :
    cavg i f ω ≤ cavg i g ω := avg_mono fun _ => h _

/-- Averaging against a function not depending on coordinate `i`. -/
lemma avg_mul_cavg {i : ι} {g : (ι → α) → ℝ} (hg : IndepC g i) (f : (ι → α) → ℝ) :
    avg (fun ω => g ω * cavg i f ω) = avg (fun ω => g ω * f ω) := by
  rw [← avg_cavg i (fun ω => g ω * f ω), cavg_mul_indep hg]

lemma avg_cavg_sq_le (i : ι) (f : (ι → α) → ℝ) :
    avg (fun ω => cavg i f ω ^ 2) ≤ avg (fun ω => f ω ^ 2) := by
  rw [← avg_cavg i (fun ω => f ω ^ 2)]
  exact avg_mono fun ω => avg_sq_le _

lemma avg_sub_cavg_sq (i : ι) (h : (ι → α) → ℝ) :
    avg (fun ω => (h ω - cavg i h ω) ^ 2)
      = avg (fun ω => h ω ^ 2) - avg (fun ω => cavg i h ω ^ 2) := by
  have e : (fun ω => (h ω - cavg i h ω) ^ 2)
      = fun ω => (h ω ^ 2 - 2 * (cavg i h ω * h ω)) + cavg i h ω ^ 2 := by
    funext ω; ring
  rw [e, avg_add, avg_sub, avg_const_mul, ← avg_mul_cavg (indepC_cavg_self i h)]
  have : (fun ω => cavg i h ω * cavg i h ω) = fun ω => cavg i h ω ^ 2 := by funext ω; ring
  rw [this]; ring

/-- Iterated coordinate averaging along a list of coordinates. -/
def lavg : List ι → ((ι → α) → ℝ) → ((ι → α) → ℝ)
  | [], f => f
  | i :: l, f => cavg i (lavg l f)

lemma cavg_lavg (i : ι) (l : List ι) (f : (ι → α) → ℝ) :
    cavg i (lavg l f) = lavg l (cavg i f) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [lavg]; rw [cavg_comm, ih]

lemma avg_lavg (l : List ι) (f : (ι → α) → ℝ) : avg (lavg l f) = avg f := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [lavg]; rw [avg_cavg, ih]

lemma indepC_lavg_mem {l : List ι} {i : ι} (hi : i ∈ l) (f : (ι → α) → ℝ) :
    IndepC (lavg l f) i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [lavg]
    rcases List.mem_cons.mp hi with rfl | h
    · exact indepC_cavg_self _ _
    · exact indepC_cavg (ih h)

lemma indepC_lavg {l : List ι} {i : ι} {f : (ι → α) → ℝ} (h : IndepC f i) :
    IndepC (lavg l f) i := by
  induction l with
  | nil => exact h
  | cons j l ih => exact indepC_cavg ih

lemma avg_lavg_sq_le (l : List ι) (f : (ι → α) → ℝ) :
    avg (fun ω => lavg l f ω ^ 2) ≤ avg (fun ω => f ω ^ 2) := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => exact le_trans (avg_cavg_sq_le j _) ih

lemma lavg_mul_indep {l : List ι} {g : (ι → α) → ℝ} (hg : ∀ i ∈ l, IndepC g i)
    (f : (ι → α) → ℝ) : lavg l (fun ω => g ω * f ω) = fun ω => g ω * lavg l f ω := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [lavg]
    rw [ih fun i hi => hg i (List.mem_cons_of_mem _ hi),
      cavg_mul_indep (hg j List.mem_cons_self)]

/-- A function depending on no coordinate is constant. -/
lemma const_of_indepC {f : (ι → α) → ℝ} (h : ∀ i, IndepC f i) (ω ω' : ι → α) : f ω = f ω' := by
  classical
  have key : ∀ J : Finset ι, f (fun j => if j ∈ J then ω' j else ω j) = f ω := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      rw [← ih, ← h i (fun j => if j ∈ J then ω' j else ω j) (ω' i)]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, Finset.mem_insert, hj]
  have := key Finset.univ
  simpa using this.symm

lemma eq_avg_of_indepC [Nonempty α] {f : (ι → α) → ℝ} (h : ∀ i, IndepC f i) (ω : ι → α) :
    f ω = avg f := by
  have : f = fun _ => f ω := funext fun ω' => const_of_indepC h ω' ω
  rw [this, avg_const]

/-- Independence: if `f` depends only on coordinates in `J` and `g` does not depend on them,
then the average of the product is the product of the averages. -/
lemma avg_mul_of_indepC [Nonempty α] (J : Finset ι) {f g : (ι → α) → ℝ}
    (hf : ∀ i ∉ J, IndepC f i) (hg : ∀ i ∈ J, IndepC g i) :
    avg (fun ω => f ω * g ω) = avg f * avg g := by
  have h1 : avg (fun ω => f ω * g ω) = avg (fun ω => g ω * lavg J.toList f ω) := by
    rw [← avg_lavg J.toList (fun ω => f ω * g ω)]
    have : (fun ω => f ω * g ω) = fun ω => g ω * f ω := by funext ω; ring
    rw [this, lavg_mul_indep (fun i hi => hg i (Finset.mem_toList.mp hi))]
  have h2 : ∀ ω, lavg J.toList f ω = avg f := by
    intro ω
    rw [← avg_lavg J.toList f]
    apply eq_avg_of_indepC
    intro i
    by_cases hi : i ∈ J
    · exact indepC_lavg_mem (Finset.mem_toList.mpr hi) f
    · exact indepC_lavg (hf i hi)
  rw [h1]
  simp only [h2, avg_mul_const]
  ring

/-- Independence for a finite family with pairwise disjoint supports. -/
lemma avg_prod_of_indepC [Nonempty α] {κ : Type*} [DecidableEq κ] (A : Finset κ)
    (J : κ → Finset ι) (f : κ → (ι → α) → ℝ)
    (hJ : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (J x) (J y))
    (hf : ∀ x ∈ A, ∀ i ∉ J x, IndepC (f x) i) :
    avg (fun ω => ∏ x ∈ A, f x ω) = ∏ x ∈ A, avg (f x) := by
  induction A using Finset.induction_on with
  | empty => simp [avg_const]
  | insert x A hx ih =>
    simp only [Finset.prod_insert hx]
    rw [avg_mul_of_indepC (J x) (hf x (Finset.mem_insert_self _ _)), ih]
    · intro y hy z hz hyz
      exact hJ y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hyz
    · intro y hy; exact hf y (Finset.mem_insert_of_mem hy)
    · intro i hi ω a
      apply Finset.prod_congr rfl
      intro y hy
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      have : i ∉ J y := fun h =>
        Finset.disjoint_left.mp
          (hJ x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hxy) hi h
      exact hf y (Finset.mem_insert_of_mem hy) i this ω a

/-- The Efron–Stein inequality on a finite product space. -/
theorem efron_stein [Nonempty α] (f : (ι → α) → ℝ) :
    avg (fun ω => f ω ^ 2) - avg f ^ 2 ≤ ∑ i, avg (fun ω => (f ω - cavg i f ω) ^ 2) := by
  have key : ∀ l : List ι, l.Nodup →
      avg (fun ω => f ω ^ 2) - avg (fun ω => lavg l f ω ^ 2)
        ≤ ∑ i ∈ l.toFinset, avg (fun ω => (f ω - cavg i f ω) ^ 2) := by
    intro l
    induction l with
    | nil => intro _; simp [lavg]
    | cons i l ih =>
      intro hnd
      have hi : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp hnd).1
      rw [List.toFinset_cons, Finset.sum_insert hi]
      have h1 := ih (List.nodup_cons.mp hnd).2
      have h2 : avg (fun ω => lavg l f ω ^ 2) - avg (fun ω => lavg (i :: l) f ω ^ 2)
          = avg (fun ω => (lavg l f ω - cavg i (lavg l f) ω) ^ 2) :=
        (avg_sub_cavg_sq i (lavg l f)).symm
      have h3 : (fun ω => (lavg l f ω - cavg i (lavg l f) ω) ^ 2)
          = fun ω => lavg l (fun ω => f ω - cavg i f ω) ω ^ 2 := by
        funext ω
        rw [cavg_lavg]
        have : ∀ (l : List ι) (f g : (ι → α) → ℝ),
            lavg l (fun ω => f ω - g ω) = fun ω => lavg l f ω - lavg l g ω := by
          intro l
          induction l with
          | nil => intro f g; rfl
          | cons j l ih => intro f g; simp only [lavg]; rw [ih, cavg_sub]
        rw [this]
      have h4 := avg_lavg_sq_le l (fun ω => f ω - cavg i f ω)
      rw [h3] at h2
      linarith
  have h := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset] at h
  have hc : ∀ ω, lavg Finset.univ.toList f ω = avg f := by
    intro ω
    rw [← avg_lavg Finset.univ.toList f]
    exact eq_avg_of_indepC (fun i => indepC_lavg_mem (Finset.mem_toList.mpr (Finset.mem_univ i)) f) ω
  simp only [hc, avg_const] at h
  exact h

/-- Coordinate-omission form of the Efron–Stein inequality. -/
theorem efron_stein_omit [Nonempty α] (f : (ι → α) → ℝ) (g : ι → (ι → α) → ℝ)
    (hg : ∀ i, IndepC (g i) i) :
    avg (fun ω => f ω ^ 2) - avg f ^ 2 ≤ ∑ i, avg (fun ω => (f ω - g i ω) ^ 2) := by
  refine le_trans (efron_stein f) (Finset.sum_le_sum fun i _ => ?_)
  have e : (fun ω => (f ω - cavg i f ω) ^ 2)
      = fun ω => ((f ω - g i ω) - cavg i (fun ω => f ω - g i ω) ω) ^ 2 := by
    funext ω
    rw [cavg_sub, cavg_of_indep (hg i)]
    ring
  rw [e, avg_sub_cavg_sq]
  have : 0 ≤ avg (fun ω => cavg i (fun ω => f ω - g i ω) ω ^ 2) := avg_nonneg fun ω => sq_nonneg _
  linarith

end coord

end

end F235
