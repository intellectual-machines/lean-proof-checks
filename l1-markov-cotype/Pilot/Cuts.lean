import Pilot.Flat

/-!
Manuscript Lemma 2.1: finite cut representation of `n` points of `ℓ₁`, with a contractive
reconstruction map back into the ambient `ℓ₁`.
-/
open Finset BigOperators

namespace Pilot

/-- Real `ℓ₁`. -/
abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1

/-- indicator of membership in a cut -/
noncomputable def ind {α : Type*} [DecidableEq α] (i : α) (B : Finset α) : ℝ := if i ∈ B then 1 else 0

lemma ind_nonneg {α : Type*} [DecidableEq α] (i : α) (B : Finset α) : 0 ≤ ind i B := by
  unfold ind; split_ifs <;> norm_num
lemma ind_of_mem {α : Type*} [DecidableEq α] {i : α} {B : Finset α} (h : i ∈ B) : ind i B = 1 := by
  simp [ind, h]
lemma ind_of_notMem {α : Type*} [DecidableEq α] {i : α} {B : Finset α} (h : i ∉ B) : ind i B = 0 := by
  simp [ind, h]

/-- One-coordinate cut decomposition: real numbers `a i` (`i ∈ S`) are recovered from nonnegative
cut weights `β B`. -/
theorem cut_real {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ) :
    ∀ (m : ℕ) (S : Finset α), S.card = m → ∃ β : Finset α → ℝ,
      (∀ B, 0 ≤ β B) ∧ β ∅ = 0 ∧ (∀ B, β B ≠ 0 → B ⊆ S) ∧
      (∀ e ∈ S, (∀ y ∈ S, a e ≤ a y) → ∀ i ∈ S, ∑ B, ind i B * β B = a i - a e) ∧
      (∀ i ∈ S, ∀ j ∈ S, ∑ B, |ind i B - ind j B| * β B = |a i - a j|) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst this
    exact ⟨fun _ => 0, by simp, rfl, by simp, by simp, by simp⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, heS, hemin⟩ := Finset.exists_min_image S a hne
    set S' := S.erase e with hS'
    have hcard : S'.card = m := by rw [Finset.card_erase_of_mem heS]; omega
    obtain ⟨β', hβ0, hβe, hβs, hβ1, hβ2⟩ := ih S' hcard
    have heS' : e ∉ S' := by simp [hS']
    have hsub : S' ⊆ S := Finset.erase_subset e S
    have hSmem : ∀ i ∈ S, i = e ∨ i ∈ S' := fun i hi => by
      by_cases h : i = e
      · left; exact h
      · right; exact Finset.mem_erase.mpr ⟨h, hi⟩
    have hzero : ∀ B, ind e B * β' B = 0 := by
      intro B
      by_cases hB : β' B = 0
      · rw [hB, mul_zero]
      · have : e ∉ B := fun h => heS' (hβs B hB h)
        rw [ind_of_notMem this, zero_mul]
    by_cases hS'e : S' = ∅
    · refine ⟨fun _ => 0, by simp, rfl, by simp, ?_, ?_⟩
      · intro e0 he0 _ i hi
        have h1 : i = e := by
          rcases hSmem i hi with h | h
          · exact h
          · rw [hS'e] at h; simp at h
        have h2 : e0 = e := by
          rcases hSmem e0 he0 with h | h
          · exact h
          · rw [hS'e] at h; simp at h
        simp [h1, h2]
      · intro i hi j hj
        have h1 : i = e := by
          rcases hSmem i hi with h | h
          · exact h
          · rw [hS'e] at h; simp at h
        have h2 : j = e := by
          rcases hSmem j hj with h | h
          · exact h
          · rw [hS'e] at h; simp at h
        simp [h1, h2]
    · have hne' : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'e
      obtain ⟨e', he'S, he'min⟩ := Finset.exists_min_image S' a hne'
      set gap := a e' - a e with hgap
      have hgap0 : 0 ≤ gap := sub_nonneg.mpr (hemin e' (hsub he'S))
      set β : Finset α → ℝ := fun B => β' B + if B = S' then gap else 0 with hβ
      have hsum1 : ∀ i, ∑ B, ind i B * β B = ∑ B, ind i B * β' B + ind i S' * gap := by
        intro i
        simp only [hβ, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single S']
        · simp
        · intro B _ hB; simp [hB]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum2 : ∀ i j, ∑ B, |ind i B - ind j B| * β B
          = ∑ B, |ind i B - ind j B| * β' B + |ind i S' - ind j S'| * gap := by
        intro i j
        simp only [hβ, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single S']
        · simp
        · intro B _ hB; simp [hB]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hinde : ind e S' = 0 := ind_of_notMem heS'
      have mixed : ∀ j ∈ S', ∑ B, |ind e B - ind j B| * β' B + |ind e S' - ind j S'| * gap
          = |a e - a j| := by
        intro j hj'
        have h1 : ∑ B, |ind e B - ind j B| * β' B = ∑ B, ind j B * β' B := by
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hB : β' B = 0
          · rw [hB, mul_zero, mul_zero]
          · have : e ∉ B := fun h => heS' (hβs B hB h)
            rw [ind_of_notMem this, zero_sub, abs_neg, abs_of_nonneg (ind_nonneg j B)]
        rw [h1, hβ1 e' he'S he'min j hj', hinde, ind_of_mem hj', zero_sub, abs_neg, abs_one, one_mul,
          hgap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hemin j (hsub hj')))]
        ring
      refine ⟨β, ?_, ?_, ?_, ?_, ?_⟩
      · intro B
        simp only [hβ]
        split_ifs
        · exact add_nonneg (hβ0 B) hgap0
        · simpa using hβ0 B
      · simp only [hβ]
        rw [hβe, if_neg (Ne.symm hS'e), add_zero]
      · intro B hB
        by_cases h : B = S'
        · rw [h]; exact hsub
        · have : β' B ≠ 0 := by
            intro h0; apply hB; simp [hβ, h0, h]
          exact (hβs B this).trans hsub
      · intro e0 he0 he0min i hi
        have hval : a e0 = a e := le_antisymm (he0min e heS) (hemin e0 he0)
        rw [hsum1, hval]
        rcases hSmem i hi with h | hi'
        · rw [h, Finset.sum_eq_zero (fun B _ => hzero B), hinde]; ring
        · rw [hβ1 e' he'S he'min i hi', ind_of_mem hi', hgap]; ring
      · intro i hi j hj
        rw [hsum2]
        rcases hSmem i hi with h | hi' <;> rcases hSmem j hj with h' | hj'
        · rw [h, h']; simp
        · rw [h]; exact mixed j hj'
        · rw [h', abs_sub_comm (a i), ← mixed i hi']
          congr 1
          · exact Finset.sum_congr rfl fun B _ => by rw [abs_sub_comm]
          · rw [abs_sub_comm]
        · rw [hβ2 i hi' j hj', ind_of_mem hi', ind_of_mem hj']; simp

lemma l1_summable (f : L1) : Summable fun k => |f k| := by
  have := (lp.memℓp f).summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa using this

lemma l1_norm (f : L1) : ‖f‖ = ∑' k, |f k| := by
  have := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) f
  simpa using this

/-- build an element of `ℓ₁` from a sequence dominated by a summable one -/
noncomputable def mkL1 (f g : ℕ → ℝ) (hg : Summable g) (h : ∀ k, |f k| ≤ g k) : L1 :=
  ⟨f, memℓp_gen (by simpa using Summable.of_nonneg_of_le (fun k => abs_nonneg (f k)) h hg)⟩

lemma mkL1_apply (f g : ℕ → ℝ) (hg : Summable g) (h : ∀ k, |f k| ≤ g k) (k : ℕ) :
    (mkL1 f g hg h) k = f k := rfl

/-- **Manuscript Lemma 2.1** (finite cut representation with ambient reconstruction). -/
theorem cuts {n : ℕ} (x : Fin n → L1) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : Fin n → ι → ℝ) (T : (ι → ℝ) → L1),
      (∀ b, 0 ≤ w b) ∧ (∀ i b, z i b = 0 ∨ z i b = 1) ∧ (∀ i, T (z i) = x i) ∧
      (∀ i j, dist (x i) (x j) = ip w (z i - z j) (z i - z j)) ∧
      (∀ u u', dist (T u) (T u') ≤ n1 w (u - u')) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Empty, inferInstance, fun _ => 0, fun i => i.elim0, fun _ => 0, fun b => b.elim,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun u u' => by simp [n1]⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    choose β hβ0 hβe _hβs hβ1 hβ2 using
      fun k : ℕ => cut_real (fun i => x i k) _ (Finset.univ : Finset (Fin n)) rfl
    choose e _he hemin using
      fun k : ℕ => Finset.exists_min_image Finset.univ (fun i => x i k) hne
    set G : ℕ → ℝ := fun k => ∑ i, |x i k| with hGdef
    have hG : Summable G := summable_sum fun i _ => l1_summable (x i)
    have hG0 : ∀ k, 0 ≤ G k := fun k => Finset.sum_nonneg fun i _ => abs_nonneg _
    have hxG : ∀ i k, |x i k| ≤ G k := fun i k =>
      Finset.single_le_sum (f := fun i => |x i k|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have hid1 : ∀ k i, ∑ B, ind i B * β k B = x i k - x (e k) k := fun k i =>
      hβ1 k (e k) (Finset.mem_univ _) (fun y _ => hemin k y (Finset.mem_univ y)) i (Finset.mem_univ i)
    have hβle : ∀ B k, |β k B| ≤ 2 * G k := by
      intro B k
      rw [abs_of_nonneg (hβ0 k B)]
      by_cases hB : B = ∅
      · rw [hB, hβe k]; linarith [hG0 k]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        have h2 : β k B ≤ ∑ B', ind i B' * β k B' := by
          have := Finset.single_le_sum (f := fun B' => ind i B' * β k B')
            (fun B' _ => mul_nonneg (ind_nonneg i B') (hβ0 k B')) (Finset.mem_univ B)
          simpa [ind_of_mem hi] using this
        rw [hid1 k i] at h2
        have h3 := le_abs_self (x i k)
        have h4 := neg_abs_le (x (e k) k)
        linarith [hxG i k, hxG (e k) k]
    set v : L1 := mkL1 (fun k => x (e k) k) G hG (fun k => hxG (e k) k) with hv
    set b : Finset (Fin n) → L1 :=
      fun B => mkL1 (fun k => β k B) (fun k => 2 * G k) (hG.mul_left 2) (hβle B) with hb
    set w : Finset (Fin n) → ℝ := fun B => ‖b B‖ with hw
    set T : (Finset (Fin n) → ℝ) → L1 := fun u => v + ∑ B, u B • b B with hT
    have hbs : ∀ B, Summable (fun k => β k B) := fun B =>
      Summable.of_nonneg_of_le (fun k => hβ0 k B) (fun k => (le_abs_self _).trans (hβle B k))
        (hG.mul_left 2)
    have hwB : ∀ B, w B = ∑' k, β k B := fun B => by
      simp only [hw]
      rw [l1_norm]
      exact tsum_congr fun k => abs_of_nonneg (hβ0 k B)
    refine ⟨Finset (Fin n), inferInstance, w, fun i B => ind i B, T, fun B => norm_nonneg _,
      ?_, ?_, ?_, ?_⟩
    · intro i B
      by_cases h : i ∈ B
      · right; exact ind_of_mem h
      · left; exact ind_of_notMem h
    · intro i
      apply lp.ext
      funext k
      simp only [hT, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul]
      show x (e k) k + ∑ B, ind i B * β k B = x i k
      rw [hid1 k i]; ring
    · intro i j
      rw [dist_eq_norm, l1_norm]
      have hk : ∀ k, |(x i - x j) k| = ∑ B, |ind i B - ind j B| * β k B := fun k => by
        rw [lp.coeFn_sub, Pi.sub_apply]
        exact (hβ2 k i (Finset.mem_univ i) j (Finset.mem_univ j)).symm
      simp only [hk]
      rw [Summable.tsum_finsetSum fun B _ => (hbs B).mul_left _]
      simp only [ip, Pi.sub_apply]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [tsum_mul_left, ← hwB B]
      have : |ind i B - ind j B| = (ind i B - ind j B) * (ind i B - ind j B) := by
        unfold ind; split_ifs <;> norm_num
      rw [this]; ring
    · intro u u'
      rw [dist_eq_norm]
      have : T u - T u' = ∑ B, (u B - u' B) • b B := by
        simp only [hT]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun B _ => by rw [sub_smul]
      rw [this]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [n1, hw, norm_smul, Real.norm_eq_abs, Pi.sub_apply]
      exact Finset.sum_congr rfl fun B _ => mul_comm _ _

end Pilot
