import F235.Model2

/-!
# Root-incidence moments (Lemma 4.4 of the paper)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace F235

noncomputable section

section general
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

lemma avg_eval (j : ι) (h : α → ℝ) : avg (fun ω : ι → α => h (ω j)) = avg h := by
  have := avg_coord j (fun (_ : ι → α) (a : α) => h a)
  rw [this]
  simp only [avg_const]

lemma avg_prod_coord (g : ι → α → ℝ) :
    avg (fun ω : ι → α => ∏ j, g j (ω j)) = ∏ j, avg (g j) := by
  rw [avg_prod_of_indepC Finset.univ (fun j => ({j} : Finset ι)) (fun j ω => g j (ω j))]
  · exact Finset.prod_congr rfl fun j _ => avg_eval j (g j)
  · intro x _ y _ hxy
    simpa using hxy
  · intro x _ i hi ω a
    have hne : x ≠ i := fun h => hi (by simp [h])
    show g x (Function.update ω i a x) = g x (ω x)
    rw [Function.update_of_ne hne]

end general

variable {n L : ℕ}

lemma count_vars (P : Finset (Fin n) → Prop) :
    ((univ : Finset (C3 n)).filter (fun c => P (vars c.1))).card
      ≤ 8 * (((univ : Finset (Fin n)).powersetCard 3).filter P).card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  calc (((univ : Finset (C3 n)).filter (fun c => P (vars c.1))).image Subtype.val).card
      ≤ ((((univ : Finset (Fin n)).powersetCard 3).filter P).biUnion
        (fun s => (univ.filter (IsCl (univ : Finset (Fin n)) 3)).filter
          (fun c => vars c = s))).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
        rw [Finset.mem_filter] at hc'
        refine Finset.mem_biUnion.mpr ⟨vars c'.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c'.2.2.1⟩, hc'.2⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, c'.2⟩, rfl⟩
    _ ≤ ∑ s ∈ (((univ : Finset (Fin n)).powersetCard 3).filter P),
          ((univ.filter (IsCl (univ : Finset (Fin n)) 3)).filter (fun c => vars c = s)).card :=
        Finset.card_biUnion_le
    _ = ∑ s ∈ (((univ : Finset (Fin n)).powersetCard 3).filter P), 2 ^ 3 :=
        Finset.sum_congr rfl (fun s hs => card_fiber _ 3 s (Finset.mem_filter.mp hs).1)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring

lemma avg_ind_le (P : Finset (Fin n) → Prop) (hn : 3 ≤ n) :
    avg (fun c : C3 n => if P (vars c.1) then (1 : ℝ) else 0)
      ≤ ((((univ : Finset (Fin n)).powersetCard 3).filter P).card : ℝ) / (n.choose 3 : ℝ) := by
  unfold avg
  rw [Finset.sum_boole, card_Cl, Finset.card_univ, Fintype.card_fin]
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h' : (((univ : Finset (C3 n)).filter (fun c => P (vars c.1))).card : ℝ)
      ≤ 8 * ((((univ : Finset (Fin n)).powersetCard 3).filter P).card : ℝ) := by
    exact_mod_cast count_vars P
  rw [div_le_div_iff₀ (by push_cast; positivity) hc]
  have := mul_le_mul_of_nonneg_right h' hc.le
  push_cast
  linarith

lemma avg_ind_le' (P : Finset (Fin n) → Prop) (hn : 3 ≤ n) (f : C3 n → ℝ)
    (h1 : ∀ c, f c ≤ 1) (h0 : ∀ c, ¬ P (vars c.1) → f c ≤ 0) :
    avg f ≤ ((((univ : Finset (Fin n)).powersetCard 3).filter P).card : ℝ) / (n.choose 3 : ℝ) := by
  refine le_trans (avg_mono fun c => ?_) (avg_ind_le P hn)
  by_cases h : P (vars c.1)
  · rw [if_pos h]; exact h1 c
  · rw [if_neg h]; exact h0 c h

lemma count_hit (R : Finset (Fin n)) (P : Finset (Fin n) → Prop)
    (hP : ∀ s, P s → ∃ x ∈ R, x ∈ s) :
    (((univ : Finset (Fin n)).powersetCard 3).filter P).card ≤ R.card * (n * n) := by
  calc (((univ : Finset (Fin n)).powersetCard 3).filter P).card
      ≤ (R.biUnion (fun x => (univ : Finset (Fin n × Fin n)).image
          (fun p => ({x, p.1, p.2} : Finset (Fin n))))).card := by
        apply Finset.card_le_card
        intro s hs
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
        obtain ⟨⟨-, hs3⟩, hPs⟩ := hs
        obtain ⟨x, hxR, hxs⟩ := hP s hPs
        have h2 : (s.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxs, hs3]
        obtain ⟨y, z, -, hyz⟩ := Finset.card_eq_two.mp h2
        refine Finset.mem_biUnion.mpr ⟨x, hxR, Finset.mem_image.mpr ⟨(y, z), Finset.mem_univ _, ?_⟩⟩
        show ({x, y, z} : Finset (Fin n)) = s
        rw [← hyz, Finset.insert_erase hxs]
    _ ≤ ∑ x ∈ R, ((univ : Finset (Fin n × Fin n)).image
          (fun p => ({x, p.1, p.2} : Finset (Fin n)))).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ R, n * n :=
        Finset.sum_le_sum (fun x _ => Finset.card_image_le.trans (by simp))
    _ = _ := by simp

lemma count_coll (R : Finset (Fin n)) (P : Finset (Fin n) → Prop)
    (hP : ∀ s, P s → ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ x ∈ s ∧ y ∈ s) :
    (((univ : Finset (Fin n)).powersetCard 3).filter P).card ≤ R.card * R.card * n := by
  calc (((univ : Finset (Fin n)).powersetCard 3).filter P).card
      ≤ ((R ×ˢ R).biUnion (fun p => (univ : Finset (Fin n)).image
          (fun z => ({p.1, p.2, z} : Finset (Fin n))))).card := by
        apply Finset.card_le_card
        intro s hs
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
        obtain ⟨⟨-, hs3⟩, hPs⟩ := hs
        obtain ⟨x, hxR, y, hyR, hxy, hxs, hys⟩ := hP s hPs
        have hys' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hys⟩
        have h1 : ((s.erase x).erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hys', Finset.card_erase_of_mem hxs, hs3]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxR, hyR⟩,
          Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩⟩
        show ({x, y, z} : Finset (Fin n)) = s
        rw [← hz, Finset.insert_erase hys', Finset.insert_erase hxs]
    _ ≤ ∑ p ∈ R ×ˢ R, ((univ : Finset (Fin n)).image
          (fun z => ({p.1, p.2, z} : Finset (Fin n)))).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ R ×ˢ R, n :=
        Finset.sum_le_sum (fun x _ => Finset.card_image_le.trans (by simp))
    _ = _ := by simp [Finset.card_product]

lemma choose_three_ge (hn : 6 ≤ n) : (n : ℝ) ^ 3 / 24 ≤ (n.choose 3 : ℝ) := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [cast_choose_three, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have h1 : 0 ≤ 3 * (n : ℝ) ^ 2 - 12 * n + 8 := by nlinarith
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ n) h1
  nlinarith

section root
variable (c0 : Finset (Lit n))

lemma p_hit_le (hc0 : IsCl Finset.univ 3 c0) (hn : 6 ≤ n) :
    avg (fun c : C3 n => if ¬ isOrd c0 c.1 then (1 : ℝ) else 0) ≤ 72 / n := by
  set P : Finset (Fin n) → Prop := fun s => ∃ x ∈ vars c0, x ∈ s with hP
  have hA := avg_ind_le' P (by omega) (fun c : C3 n => if ¬ isOrd c0 c.1 then (1 : ℝ) else 0)
    (fun c => by split_ifs <;> norm_num)
    (fun c hc => by
      by_cases h : isOrd c0 c.1
      · rw [if_neg (not_not.mpr h)]
      · exfalso
        apply hc
        obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact ⟨l.1, (mem_rootL.mp hl).2, Finset.mem_image_of_mem _ (mem_rootL.mp hl).1⟩)
  refine le_trans hA ?_
  have hcount := count_hit (n := n) (vars c0) P (fun s h => h)
  rw [hc0.2.1] at hcount
  have hch := choose_three_ge hn
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hcount' := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hcount'
  have hpos : (0 : ℝ) < n.choose 3 := lt_of_lt_of_le (by positivity) hch
  rw [div_le_div_iff₀ hpos (by linarith)]
  have a := mul_le_mul_of_nonneg_right hcount' (by linarith : (0 : ℝ) ≤ n)
  have b : 3 * ((n : ℝ) * n) * n = 72 * ((n : ℝ) ^ 3 / 24) := by ring
  linarith

lemma p_coll_le (hc0 : IsCl Finset.univ 3 c0) (hn : 6 ≤ n) :
    avg (fun c : C3 n => if 2 ≤ (rootL c0 c.1).card then (1 : ℝ) else 0) ≤ 216 / (n : ℝ) ^ 2 := by
  set P : Finset (Fin n) → Prop :=
    fun s => ∃ x ∈ vars c0, ∃ y ∈ vars c0, x ≠ y ∧ x ∈ s ∧ y ∈ s with hP
  have hA := avg_ind_le' P (by omega)
    (fun c : C3 n => if 2 ≤ (rootL c0 c.1).card then (1 : ℝ) else 0)
    (fun c => by split_ifs <;> norm_num)
    (fun c hc => by
      by_cases h : 2 ≤ (rootL c0 c.1).card
      · exfalso
        apply hc
        obtain ⟨l, hl, l', hl', hne⟩ := Finset.one_lt_card.mp h
        have hl2 := mem_rootL.mp hl
        have hl2' := mem_rootL.mp hl'
        refine ⟨l.1, hl2.2, l'.1, hl2'.2, ?_, Finset.mem_image_of_mem _ hl2.1,
          Finset.mem_image_of_mem _ hl2'.1⟩
        intro heq
        exact hne (c.2.injOn (Finset.mem_coe.mpr hl2.1) (Finset.mem_coe.mpr hl2'.1) heq)
      · rw [if_neg h])
  refine le_trans hA ?_
  have hcount := count_coll (n := n) (vars c0) P (fun s h => h)
  rw [hc0.2.1] at hcount
  have hch := choose_three_ge hn
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hcount' := (Nat.cast_le (α := ℝ)).mpr hcount
  push_cast at hcount'
  have hpos : (0 : ℝ) < n.choose 3 := lt_of_lt_of_le (by positivity) hch
  rw [div_le_div_iff₀ hpos (by positivity)]
  have a := mul_le_mul_of_nonneg_right hcount' (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  have b : 3 * 3 * (n : ℝ) * (n : ℝ) ^ 2 = 216 * ((n : ℝ) ^ 3 / 24) := by ring
  linarith

/-- The bound of Proposition 4.3 as a function of the exposure. -/
def Bnd (i : Fin L) (ω : Fin L → C3 n) : ℝ :=
  if Vc c0 i ω = 0 then 128 * (dpar c0 i ω : ℝ) ^ 3
  else if Vc c0 i ω = 1 then 16 * L * pw (dpar c0 i ω)
  else (L : ℝ) ^ 2

/-- The absolute constant bounding `E D_i^2`. -/
def Cmom : ℝ := 128 * Real.exp 5040 + 16 * 8 * 216 * 100 * Real.exp 5040 + 10000 * 216 ^ 2

theorem moments (hc0 : IsCl Finset.univ 3 c0) (hn : 6 ≤ n) (i : Fin L)
    (hL : (L : ℝ) ≤ 10 * n) :
    avg (fun ω : Fin L → C3 n => Bnd c0 i ω) ≤ Cmom := by
  have : Nonempty (C3 n) := Cl_nonempty (by simp; omega)
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set colI : C3 n → ℝ := fun c => if 2 ≤ (rootL c0 c.1).card then (1 : ℝ) else 0 with hcolI
  set hitI : C3 n → ℝ := fun c => if ¬ isOrd c0 c.1 then (1 : ℝ) else 0 with hhitI
  set A : Fin L → C3 n → ℝ := fun j c => if j ≠ i ∧ ¬ isOrd c0 c.1 then 8 else 1 with hA
  set colJ : Fin L → C3 n → ℝ :=
    fun j c => if j ≠ i ∧ 2 ≤ (rootL c0 c.1).card then (1 : ℝ) else 0 with hcolJ
  set E8 : (Fin L → C3 n) → ℝ := fun ω => ∏ j, A j (ω j) with hE8
  set ρ : ℝ := 1 + 504 / n with hρ
  set pc : ℝ := 216 / (n : ℝ) ^ 2 with hpc
  have hρ1 : 1 ≤ ρ := by rw [hρ]; have : (0 : ℝ) ≤ 504 / n := by positivity
                         linarith
  have hpc0 : 0 ≤ pc := by rw [hpc]; positivity
  have hA_pos : ∀ j c, 1 ≤ A j c := by intro j c; simp only [hA]; split_ifs <;> norm_num
  have hA_le : ∀ j c, A j c ≤ 8 := by intro j c; simp only [hA]; split_ifs <;> norm_num
  have hcolJ0 : ∀ j c, 0 ≤ colJ j c := by intro j c; simp only [hcolJ]; split_ifs <;> norm_num
  have hcolI0 : ∀ c, 0 ≤ colI c := by intro c; simp only [hcolI]; split_ifs <;> norm_num
  have hcolJI : ∀ j c, colJ j c ≤ colI c := by
    intro j c; simp only [hcolJ, hcolI]
    by_cases h : 2 ≤ (rootL c0 c.1).card
    · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_neg h, if_neg (fun h' => h h'.2)]
  have hE8_pos : ∀ ω, 0 ≤ E8 ω := fun ω =>
    Finset.prod_nonneg fun j _ => le_trans zero_le_one (hA_pos j (ω j))
  have hE8_eq : ∀ ω, E8 ω = 8 ^ (Zc c0 i ω) := by
    intro ω
    simp only [hE8, hA, Zc, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have hd_le : ∀ ω, (dpar c0 i ω : ℝ) ^ 3 ≤ E8 ω := by
    intro ω
    rw [hE8_eq]
    have h1 : dpar c0 i ω ≤ 2 ^ (Zc c0 i ω) := by
      unfold dpar
      exact max_le Nat.one_le_two_pow (Nat.lt_two_pow_self).le
    have h2 : (dpar c0 i ω : ℝ) ≤ 2 ^ (Zc c0 i ω) := by exact_mod_cast h1
    calc (dpar c0 i ω : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (Zc c0 i ω)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2 3
      _ = 8 ^ (Zc c0 i ω) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpw_le : ∀ ω, pw (dpar c0 i ω) ≤ E8 ω := by
    intro ω
    refine le_trans ?_ (hd_le ω)
    have hd1 : (1 : ℝ) ≤ (dpar c0 i ω : ℝ) := by exact_mod_cast dpar_pos c0 i ω
    rw [pw_eq (by linarith)]
    have hs : Real.sqrt (dpar c0 i ω) ≤ (dpar c0 i ω : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hs0 := Real.sqrt_nonneg (dpar c0 i ω : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ (dpar c0 i ω : ℝ))]
  have hV : ∀ ω, ∑ j, colJ j (ω j) = (Vc c0 i ω : ℝ) := by
    intro ω
    simp only [hcolJ, Vc, Finset.sum_boole]
  -- pointwise bound
  have hpt : ∀ ω : Fin L → C3 n, Bnd c0 i ω
      ≤ 128 * E8 ω + 16 * L * ∑ j, colJ j (ω j) * E8 ω
        + (L : ℝ) ^ 2 * ∑ j, ∑ j', (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0) := by
    intro ω
    have hCC0 : ∀ j j', 0 ≤ (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0) := by
      intro j j'; split_ifs
      · exact mul_nonneg (hcolJ0 _ _) (hcolJ0 _ _)
      · exact le_rfl
    have hS2 : 0 ≤ ∑ j, ∑ j', (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => hCC0 j j'
    have hS1 : ∑ j, colJ j (ω j) * E8 ω = (Vc c0 i ω : ℝ) * E8 ω := by
      rw [← Finset.sum_mul, hV]
    have hVE : 0 ≤ (Vc c0 i ω : ℝ) * E8 ω := mul_nonneg (Nat.cast_nonneg _) (hE8_pos ω)
    have hL2 : 0 ≤ (L : ℝ) ^ 2 := by positivity
    unfold Bnd
    by_cases hV0 : Vc c0 i ω = 0
    · rw [if_pos hV0, hS1]
      have := hd_le ω
      nlinarith [mul_nonneg hL2 hS2, mul_nonneg hL0 hVE]
    rw [if_neg hV0]
    by_cases hV1 : Vc c0 i ω = 1
    · rw [if_pos hV1, hS1, hV1]
      have := hpw_le ω
      have h3 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 16 * L)
      have := hE8_pos ω
      push_cast
      nlinarith [mul_nonneg hL2 hS2]
    · rw [if_neg hV1]
      have hV2 : 1 < (univ.filter (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card)).card := by
        have : Vc c0 i ω = (univ.filter
          (fun j : Fin L => j ≠ i ∧ 2 ≤ (rootL c0 (ω j).1).card)).card := rfl
        omega
      obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.mp hV2
      rw [Finset.mem_filter] at hj hj'
      have hone : (1 : ℝ) ≤ ∑ j, ∑ j', (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0) := by
        calc (1 : ℝ) = (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0) := by
              rw [if_pos hne]; simp only [hcolJ]; rw [if_pos hj.2, if_pos hj'.2]; norm_num
          _ ≤ ∑ j'', (if j ≠ j'' then colJ j (ω j) * colJ j'' (ω j'') else 0) :=
              Finset.single_le_sum (f := fun j'' =>
                (if j ≠ j'' then colJ j (ω j) * colJ j'' (ω j'') else 0))
                (fun j'' _ => hCC0 j j'') (Finset.mem_univ j')
          _ ≤ _ := Finset.single_le_sum (f := fun j =>
                ∑ j'', (if j ≠ j'' then colJ j (ω j) * colJ j'' (ω j'') else 0))
                (fun j _ => Finset.sum_nonneg fun j'' _ => hCC0 j j'') (Finset.mem_univ j)
      have := hE8_pos ω
      rw [hS1]
      nlinarith [mul_le_mul_of_nonneg_left hone hL2, mul_nonneg hL0 hVE]
  -- single-coordinate averages
  have hAavg : ∀ j, avg (A j) ≤ ρ := by
    intro j
    have h1 : ∀ c, A j c ≤ 1 + 7 * hitI c := by
      intro c; simp only [hA, hhitI]
      by_cases h : isOrd c0 c.1
      · rw [if_neg (fun h' => h'.2 h), if_neg (not_not.mpr h)]; norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    refine le_trans (avg_mono h1) ?_
    rw [avg_add, avg_const, avg_const_mul, hρ]
    have := p_hit_le c0 hc0 hn
    have e : (504 : ℝ) / n = 7 * (72 / n) := by ring
    rw [e]; linarith
  have hAavg0 : ∀ j, 0 ≤ avg (A j) := fun j => avg_nonneg fun c => le_trans zero_le_one (hA_pos j c)
  have hcolIavg : avg colI ≤ pc := p_coll_le c0 hc0 hn
  have hcolJavg : ∀ j, avg (colJ j) ≤ pc := fun j => le_trans (avg_mono (hcolJI j)) hcolIavg
  have hρL : ρ ^ L ≤ Real.exp 5040 := by
    have h1 : ρ ≤ Real.exp (504 / n) := by
      rw [hρ]; have := Real.add_one_le_exp (504 / (n : ℝ)); linarith
    calc ρ ^ L ≤ Real.exp (504 / n) ^ L := pow_le_pow_left₀ (by linarith) h1 L
      _ = Real.exp (L * (504 / n)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 5040 := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have hE8avg : avg E8 ≤ ρ ^ L := by
    simp only [hE8]
    rw [avg_prod_coord]
    calc ∏ j, avg (A j) ≤ ∏ _j : Fin L, ρ :=
          Finset.prod_le_prod₀ (fun j _ => hAavg0 j) (fun j _ => hAavg j)
      _ = ρ ^ L := by simp
  have hterm2 : ∀ j0 : Fin L, avg (fun ω : Fin L → C3 n => colJ j0 (ω j0) * E8 ω)
      ≤ 8 * pc * ρ ^ L := by
    intro j0
    set B : Fin L → C3 n → ℝ := fun j c => if j = j0 then 8 * colI c else A j c with hB
    have hBle : ∀ ω : Fin L → C3 n, colJ j0 (ω j0) * E8 ω ≤ ∏ j, B j (ω j) := by
      intro ω
      simp only [hE8]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (ω j)) (Finset.mem_univ j0),
        ← Finset.mul_prod_erase Finset.univ (fun j => B j (ω j)) (Finset.mem_univ j0)]
      have e : ∏ j ∈ Finset.univ.erase j0, B j (ω j) = ∏ j ∈ Finset.univ.erase j0, A j (ω j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [hB, if_neg (Finset.ne_of_mem_erase hj)]
      rw [e, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _
        (Finset.prod_nonneg fun j _ => le_trans zero_le_one (hA_pos j (ω j)))
      simp only [hB, if_true]
      have a1 := hcolJI j0 (ω j0)
      have a2 := hA_le j0 (ω j0)
      have a3 := hcolJ0 j0 (ω j0)
      have a4 := hA_pos j0 (ω j0)
      nlinarith
    refine le_trans (avg_mono hBle) ?_
    rw [avg_prod_coord]
    have hB0 : ∀ j, 0 ≤ avg (B j) := by
      intro j; apply avg_nonneg; intro c; simp only [hB]
      split_ifs
      · have := hcolI0 c; linarith
      · exact le_trans zero_le_one (hA_pos j c)
    rw [← Finset.mul_prod_erase Finset.univ (fun j => avg (B j)) (Finset.mem_univ j0)]
    have hb1 : avg (B j0) ≤ 8 * pc := by
      have : B j0 = fun c => 8 * colI c := by funext c; simp only [hB, if_true]
      rw [this, avg_const_mul]; linarith
    have hb2 : ∏ j ∈ Finset.univ.erase j0, avg (B j) ≤ ρ ^ L := by
      calc ∏ j ∈ Finset.univ.erase j0, avg (B j) ≤ ∏ _j ∈ Finset.univ.erase j0, ρ := by
            apply Finset.prod_le_prod₀ (fun j _ => hB0 j)
            intro j hj
            have : B j = A j := by funext c; simp only [hB, if_neg (Finset.ne_of_mem_erase hj)]
            rw [this]; exact hAavg j
        _ = ρ ^ (Finset.univ.erase j0).card := by simp
        _ ≤ ρ ^ L := pow_le_pow_right₀ hρ1 ((Finset.card_le_univ _).trans (by simp))
    exact mul_le_mul hb1 hb2 (Finset.prod_nonneg fun j _ => hB0 j) (by positivity)
  have hterm3 : ∀ j j' : Fin L, avg (fun ω : Fin L → C3 n =>
      (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0)) ≤ pc ^ 2 := by
    intro j j'
    by_cases hjj : j = j'
    · simp only [hjj, ne_eq, not_true_eq_false, if_false]
      apply avg_le_of_le (by positivity)
      intro _; positivity
    · simp only [if_pos hjj]
      rw [avg_mul_of_indepC ({j} : Finset (Fin L))
        (f := fun ω : Fin L → C3 n => colJ j (ω j)) (g := fun ω : Fin L → C3 n => colJ j' (ω j'))]
      · rw [avg_eval, avg_eval, sq]
        exact mul_le_mul (hcolJavg j) (hcolJavg j') (avg_nonneg (hcolJ0 j')) hpc0
      · intro k hk ω a
        have hne : j ≠ k := fun h => hk (by simp [h])
        show colJ j (Function.update ω k a j) = colJ j (ω j)
        rw [Function.update_of_ne hne]
      · intro k hk ω a
        have hk' : k = j := by simpa using hk
        have hne : j' ≠ k := fun h => hjj (hk' ▸ h.symm)
        show colJ j' (Function.update ω k a j') = colJ j' (ω j')
        rw [Function.update_of_ne hne]
  -- assemble
  have hsum : avg (fun ω : Fin L → C3 n => Bnd c0 i ω)
      ≤ 128 * ρ ^ L + 16 * L * (L * (8 * pc * ρ ^ L)) + (L : ℝ) ^ 2 * (L * (L * pc ^ 2)) := by
    refine le_trans (avg_mono hpt) ?_
    rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul, avg_sum, avg_sum]
    have s2 : ∑ j : Fin L, avg (fun ω : Fin L → C3 n => colJ j (ω j) * E8 ω)
        ≤ L * (8 * pc * ρ ^ L) := by
      calc _ ≤ ∑ _j : Fin L, 8 * pc * ρ ^ L := Finset.sum_le_sum fun j _ => hterm2 j
        _ = _ := by simp
    have s3 : ∑ j : Fin L, avg (fun ω : Fin L → C3 n =>
        ∑ j', (if j ≠ j' then colJ j (ω j) * colJ j' (ω j') else 0)) ≤ L * (L * pc ^ 2) := by
      calc _ ≤ ∑ _j : Fin L, (L : ℝ) * pc ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            rw [avg_sum]
            calc _ ≤ ∑ _j' : Fin L, pc ^ 2 := Finset.sum_le_sum fun j' _ => hterm3 j j'
              _ = _ := by simp
        _ = _ := by simp
    have := mul_le_mul_of_nonneg_left hE8avg (by norm_num : (0 : ℝ) ≤ 128)
    have := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 16 * L)
    have := mul_le_mul_of_nonneg_left s3 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
    linarith
  refine le_trans hsum ?_
  unfold Cmom
  have hnpos : (0 : ℝ) < n := by linarith
  have hLL : (L : ℝ) ^ 2 ≤ 100 * (n : ℝ) ^ 2 := by nlinarith
  have hρ0 : 0 ≤ ρ ^ L := by positivity
  have e2 : 16 * (L : ℝ) * (L * (8 * pc * ρ ^ L))
      = 16 * 8 * 216 * ((L : ℝ) ^ 2 / (n : ℝ) ^ 2) * ρ ^ L := by
    rw [hpc]; field_simp
  have e3 : (L : ℝ) ^ 2 * (L * (L * pc ^ 2))
      = 216 ^ 2 * ((L : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 2 := by
    rw [hpc]; field_simp
  have hr : (L : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]; exact hLL
  have hr0 : 0 ≤ (L : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
  rw [e2, e3]
  have t1 : 16 * 8 * 216 * ((L : ℝ) ^ 2 / (n : ℝ) ^ 2) * ρ ^ L
      ≤ 16 * 8 * 216 * 100 * Real.exp 5040 := by
    have := mul_le_mul hr hρL hρ0 (by norm_num : (0 : ℝ) ≤ 100)
    nlinarith
  have t2 : (216 : ℝ) ^ 2 * ((L : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ 2 ≤ 10000 * 216 ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2
    nlinarith
  nlinarith

end root

end

end F235
