import Influence.Defs

/-!
Counting statements about uniform `m`-blocks: `StmtCount` and `StmtCapture`
(manuscript Lemma 3.2, capturing a support at one vertex).
-/
open Finset BigOperators

namespace Influence.Count

/-- Subsets of size `m` of `s` containing `v`, counted through the complement and Pascal. -/
lemma card_filter_mem_add {α : Type*} [DecidableEq α] (s : Finset α) (v : α) (hv : v ∈ s)
    (c : ℕ) (hc : s.card = c + 1) (m : ℕ) :
    ((s.powersetCard m).filter (fun B => v ∈ B)).card + Nat.choose c m
      = Nat.choose (c + 1) m := by
  have h1 : (s.powersetCard m).filter (fun B => ¬ v ∈ B) = (s.erase v).powersetCard m := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  have h2 := Finset.card_filter_add_card_filter_not (s := s.powersetCard m) (fun B => v ∈ B)
  rw [h1, card_powersetCard, card_powersetCard, card_erase_of_mem hv, hc,
    Nat.add_sub_cancel] at h2
  exact h2

/-- The number of `m`-blocks through a vertex is an `m/n` share of all blocks. -/
lemma N1 (n m : ℕ) (hm : 1 ≤ m) (v : Fin n) :
    ((blocks n m).filter (fun B => v ∈ B)).card * n = m * Nat.choose n m := by
  obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n1, rfl⟩ : ∃ n1, n = n1 + 1 := ⟨n - 1, by have := v.isLt; omega⟩
  have h := card_filter_mem_add (univ : Finset (Fin (n1 + 1))) v (mem_univ v) n1 (by simp)
    (m1 + 1)
  have p := Nat.choose_succ_succ' n1 m1
  have q := Nat.add_one_mul_choose_eq n1 m1
  have hc : ((blocks (n1 + 1) (m1 + 1)).filter (fun B => v ∈ B)).card = Nat.choose n1 m1 := by
    unfold blocks
    omega
  rw [hc]
  linarith

/-- Blocks through two distinct vertices are an `(m-1)/(n-1)` share of blocks through one. -/
lemma N2 (n m n1 m1 : ℕ) (hn : n = n1 + 1) (hm : m = m1 + 1) (u w : Fin n) (huw : u ≠ w) :
    ((blocks n m).filter (fun B => u ∈ B ∧ w ∈ B)).card * n1
      = m1 * ((blocks n m).filter (fun B => u ∈ B)).card := by
  subst hn hm
  unfold blocks
  rcases n1 with _ | n2
  · have h1 := u.isLt
    have h2 := w.isLt
    exact absurd (Fin.ext (by omega)) huw
  have hP := card_filter_mem_add (univ : Finset (Fin (n2 + 1 + 1))) u (mem_univ u) (n2 + 1)
    (by simp) (m1 + 1)
  have hR := card_filter_mem_add ((univ : Finset (Fin (n2 + 1 + 1))).erase w) u
    (mem_erase.2 ⟨huw, mem_univ u⟩) n2 (by simp) (m1 + 1)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ((univ : Finset (Fin (n2 + 1 + 1))).powersetCard (m1 + 1)).filter (fun B => u ∈ B))
    (fun B => w ∈ B)
  rw [filter_filter, filter_filter] at hsplit
  have hE : ((univ : Finset (Fin (n2 + 1 + 1))).powersetCard (m1 + 1)).filter
        (fun B => u ∈ B ∧ ¬ w ∈ B)
      = (((univ : Finset (Fin (n2 + 1 + 1))).erase w).powersetCard (m1 + 1)).filter
        (fun B => u ∈ B) := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  rw [hE] at hsplit
  have p1 := Nat.choose_succ_succ' (n2 + 1) m1
  have p2 := Nat.choose_succ_succ' n2 m1
  rcases m1 with _ | m2
  · simp only [Nat.choose_zero_right] at p1 p2
    have hQ : (((univ : Finset (Fin (n2 + 1 + 1))).powersetCard (0 + 1)).filter
        (fun B => u ∈ B ∧ w ∈ B)).card = 0 := by omega
    rw [hQ]
    simp
  · have p3 := Nat.choose_succ_succ' n2 m2
    have q := Nat.add_one_mul_choose_eq n2 m2
    have hQ : (((univ : Finset (Fin (n2 + 1 + 1))).powersetCard (m2 + 1 + 1)).filter
        (fun B => u ∈ B ∧ w ∈ B)).card = Nat.choose n2 m2 := by omega
    have hP' : (((univ : Finset (Fin (n2 + 1 + 1))).powersetCard (m2 + 1 + 1)).filter
        (fun B => u ∈ B)).card = Nat.choose (n2 + 1) (m2 + 1) := by omega
    rw [hQ, hP']
    linarith

theorem count : Influence.StmtCount := by
  intro n r m hm hmn e
  obtain ⟨A, hA⟩ : ∃ A, A = (blocks n m).filter
      (fun B => e ∈ (freeEdges B : Finset (Edge n r))) := ⟨_, rfl⟩
  rw [← hA]
  have hsub : A ⊆ e.1.biUnion (fun v => (blocks n m).filter (fun B => v ∈ B)) := by
    intro B hB
    rw [hA] at hB
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    simp only [freeEdges, mem_filter, mem_univ, true_and] at hB2
    obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.1 hB2
    exact mem_biUnion.2 ⟨v, hv1, mem_filter.2 ⟨hB1, hv2⟩⟩
  have h1 : A.card ≤ ∑ v ∈ e.1, ((blocks n m).filter (fun B => v ∈ B)).card :=
    (card_le_card hsub).trans card_biUnion_le
  have h3 : A.card * n ≤ r * (m * Nat.choose n m) := by
    calc A.card * n
        ≤ (∑ v ∈ e.1, ((blocks n m).filter (fun B => v ∈ B)).card) * n :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ v ∈ e.1, m * Nat.choose n m := by
          rw [sum_mul]
          exact sum_congr rfl (fun v _ => N1 n m hm v)
      _ = r * (m * Nat.choose n m) := by rw [sum_const, e.2, smul_eq_mul]
  have hc : (blocks n m).card = Nat.choose n m := by simp [blocks]
  rw [hc]
  have h4 : (A.card : ℝ) * n ≤ r * (m * Nat.choose n m) := by exact_mod_cast h3
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith

theorem capture : Influence.StmtCapture := by
  intro n r m hr hrn hm hmn k hk hhyp S hS hSL
  obtain ⟨V, hV⟩ : ∃ V, V = S.biUnion (fun e : Edge n r => e.1) := ⟨_, rfl⟩
  have hmemV : ∀ x, x ∈ V ↔ ∃ e ∈ S, x ∈ e.1 := by
    intro x
    rw [hV, mem_biUnion]
  have hsubV : ∀ e ∈ S, e.1 ⊆ V := by
    intro e he x hx
    exact (hmemV x).2 ⟨e, he, hx⟩
  have hVne : V.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.1 hS
    have h0 : 0 < e.1.card := by rw [e.2]; omega
    obtain ⟨x, hx⟩ := card_pos.1 h0
    exact ⟨x, hsubV e he hx⟩
  obtain ⟨u, huV, humin⟩ := V.exists_min_image
    (fun x => (S.filter (fun e : Edge n r => x ∈ e.1)).card) hVne
  obtain ⟨D, hD⟩ : ∃ D, D = (S.filter (fun e : Edge n r => u ∈ e.1)).card := ⟨_, rfl⟩
  have humin' : ∀ x ∈ V, D ≤ (S.filter (fun e : Edge n r => x ∈ e.1)).card := by
    intro x hx
    rw [hD]
    exact humin x hx
  have hD1 : 1 ≤ D := by
    obtain ⟨e, he, hue⟩ := (hmemV u).1 huV
    rw [hD]
    exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hue⟩⟩
  have hsum : ∑ x ∈ V, (S.filter (fun e : Edge n r => x ∈ e.1)).card = r * S.card := by
    simp only [card_filter]
    rw [sum_comm]
    have h1 : ∀ e ∈ S, (∑ x ∈ V, if x ∈ e.1 then 1 else 0) = r := by
      intro e he
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hsubV e he), e.2]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
  have hvd : V.card * D ≤ r * S.card := by
    have h1 := Finset.card_nsmul_le_sum V _ D humin'
    rwa [smul_eq_mul, hsum] at h1
  have hsv : S.card ≤ V.card ^ r := by
    have h1 : S.card ≤ (V.powersetCard r).card :=
      card_le_card_of_injOn (fun e : Edge n r => e.1)
        (fun e he => mem_coe.2 (mem_powersetCard.2 ⟨hsubV e (mem_coe.1 he), e.2⟩))
        (Subtype.val_injective.injOn)
    rw [card_powersetCard] at h1
    exact h1.trans (Nat.choose_le_pow _ _)
  have hVle : V.card ≤ r * S.card := by
    calc V.card ≤ ∑ e ∈ S, e.1.card := by rw [hV]; exact card_biUnion_le
      _ = ∑ e ∈ S, r := sum_congr rfl (fun e _ => e.2)
      _ = r * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- real-power step
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (r : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hs0 : (0 : ℝ) ≤ S.card := by linarith
  have hvpos : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have ht : 0 < k / r := div_pos hk hr0
  have ha : (S.card : ℝ) ^ (((r : ℝ) - 1) / r) ≤ k / r := by
    have h := Real.rpow_le_rpow hs0 hSL (z := ((r : ℝ) - 1) / r)
      (div_nonneg (by linarith) hr0.le)
    have he : (r : ℝ) / (r - 1) * ((r - 1) / r) = 1 := by
      rw [div_mul_div_comm, mul_comm (r : ℝ) ((r : ℝ) - 1),
        div_self (mul_ne_zero hr1 hr0.ne')]
    rw [← Real.rpow_mul ht.le, he, Real.rpow_one] at h
    exact h
  have hb : (S.card : ℝ) ^ ((r : ℝ)⁻¹) ≤ V.card := by
    have hsv' : (S.card : ℝ) ≤ (V.card : ℝ) ^ r := by exact_mod_cast hsv
    have h := Real.rpow_le_rpow hs0 hsv' (z := (r : ℝ)⁻¹) (inv_nonneg.2 hr0.le)
    rwa [Real.pow_rpow_inv_natCast hvpos.le (by omega)] at h
  have hsplit : (S.card : ℝ) ^ (((r : ℝ) - 1) / r) * (S.card : ℝ) ^ ((r : ℝ)⁻¹)
      = (S.card : ℝ) := by
    have he : ((r : ℝ) - 1) / r + (r : ℝ)⁻¹ = 1 := by
      rw [← one_div, ← add_div, sub_add_cancel, div_self hr0.ne']
    rw [← Real.rpow_add (by linarith), he, Real.rpow_one]
  have hsle : (S.card : ℝ) ≤ k / r * V.card := by
    calc (S.card : ℝ) = (S.card : ℝ) ^ (((r : ℝ) - 1) / r) * (S.card : ℝ) ^ ((r : ℝ)⁻¹) :=
          hsplit.symm
      _ ≤ k / r * V.card := mul_le_mul ha hb (Real.rpow_nonneg hs0 _) ht.le
  have hDk : (D : ℝ) ≤ k := by
    have h1 : (V.card : ℝ) * D ≤ r * S.card := by exact_mod_cast hvd
    have h2 : (r : ℝ) * S.card ≤ r * (k / r * V.card) := mul_le_mul_of_nonneg_left hsle hr0.le
    have h3 : (r : ℝ) * (k / r * V.card) = V.card * k := by
      rw [← mul_assoc, mul_div_assoc', mul_comm (r : ℝ) k, mul_div_assoc, div_self hr0.ne',
        mul_one, mul_comm]
    exact le_of_mul_le_mul_left (by linarith) hvpos
  have hVL : (V.card : ℝ) ≤ r * (k / r) ^ ((r : ℝ) / (r - 1)) := by
    have h1 : (V.card : ℝ) ≤ r * S.card := by exact_mod_cast hVle
    exact h1.trans (mul_le_mul_of_nonneg_left hSL hr0.le)
  -- counting blocks
  obtain ⟨n1, hn⟩ : ∃ n1, n = n1 + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  have hP := N1 n m hm u
  obtain ⟨P, hPdef⟩ : ∃ P, P = ((blocks n m).filter (fun B => u ∈ B)).card := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hQ : ∀ w ∈ V.erase u,
      ((blocks n m).filter (fun B => u ∈ B ∧ w ∈ B)).card * n1 = m1 * P := by
    intro w hw
    rw [hPdef]
    exact N2 n m n1 m1 hn hm1 u w (ne_of_mem_erase hw).symm
  obtain ⟨G, hG⟩ : ∃ G, G = (blocks n m).filter
      (fun B => u ∈ B ∧ ∀ w ∈ V, w ≠ u → w ∉ B) := ⟨_, rfl⟩
  have hcover : (blocks n m).filter (fun B => u ∈ B) ⊆ G ∪ (V.erase u).biUnion
      (fun w => (blocks n m).filter (fun B => u ∈ B ∧ w ∈ B)) := by
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    by_cases h : ∀ w ∈ V, w ≠ u → w ∉ B
    · refine mem_union_left _ ?_
      rw [hG]
      exact mem_filter.2 ⟨hB1, hB2, h⟩
    · have h' : ∃ w, w ∈ V ∧ w ≠ u ∧ w ∈ B := by
        by_contra hc
        exact h (fun w hwV hwu hwB => hc ⟨w, hwV, hwu, hwB⟩)
      obtain ⟨w, hwV, hwu, hwB⟩ := h'
      exact mem_union_right _ (mem_biUnion.2
        ⟨w, mem_erase.2 ⟨hwu, hwV⟩, mem_filter.2 ⟨hB1, hB2, hwB⟩⟩)
  have hcount : P * n1 ≤ G.card * n1 + V.card * (m1 * P) := by
    have h1 : P ≤ G.card
        + ∑ w ∈ V.erase u, ((blocks n m).filter (fun B => u ∈ B ∧ w ∈ B)).card := by
      rw [hPdef]
      exact (card_le_card hcover).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    calc P * n1
        ≤ (G.card + ∑ w ∈ V.erase u,
            ((blocks n m).filter (fun B => u ∈ B ∧ w ∈ B)).card) * n1 :=
          Nat.mul_le_mul_right _ h1
      _ = G.card * n1 + ∑ w ∈ V.erase u, m1 * P := by
          rw [add_mul, sum_mul, sum_congr rfl hQ]
      _ = G.card * n1 + (V.erase u).card * (m1 * P) := by rw [sum_const, smul_eq_mul]
      _ ≤ G.card * n1 + V.card * (m1 * P) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_erase_le)) _
  refine le_trans (b := (G.card : ℝ)) ?_ (Nat.cast_le.2 (card_le_card ?_))
  · have hbc : (blocks n m).card = Nat.choose n m := by simp [blocks]
    rw [hbc]
    have hPR : (P : ℝ) * n = m * (Nat.choose n m) := by exact_mod_cast hP
    have hcR : (P : ℝ) * n1 ≤ G.card * n1 + V.card * (m1 * P) := by exact_mod_cast hcount
    have hnR : (n : ℝ) = n1 + 1 := by exact_mod_cast hn
    have hmR : (m : ℝ) = m1 + 1 := by exact_mod_cast hm1
    have hn1pos : (0 : ℝ) < n1 := by exact_mod_cast (by omega : 0 < n1)
    have hm1nn : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
    have hPnn : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have e1 : (m : ℝ) - 1 = m1 := by linarith
    have e2 : (n : ℝ) - 1 = n1 := by linarith
    rw [e1, e2, div_le_iff₀ hn1pos] at hhyp
    have hvm : (V.card : ℝ) * m1 ≤ n1 / 2 := by
      have := mul_le_mul_of_nonneg_right hVL hm1nn
      linarith
    have hPG : (P : ℝ) / 2 ≤ G.card := by
      have h4 : (V.card : ℝ) * m1 * P ≤ n1 / 2 * P := mul_le_mul_of_nonneg_right hvm hPnn
      have h5 : (P : ℝ) / 2 * n1 ≤ G.card * n1 := by nlinarith
      exact le_of_mul_le_mul_right h5 hn1pos
    have hnpos : (0 : ℝ) < n := by rw [hnR]; linarith
    have hPe : (P : ℝ) = m * (Nat.choose n m) / n := by
      rw [eq_div_iff hnpos.ne']
      exact hPR
    calc (m : ℝ) / (2 * n) * (Nat.choose n m) = (m * (Nat.choose n m) / n) / 2 := by ring
      _ = P / 2 := by rw [hPe]
      _ ≤ G.card := hPG
  · intro B hB
    rw [hG] at hB
    obtain ⟨hB1, hB2, hB3⟩ := mem_filter.1 hB
    have hEq : S ∩ freeEdges B = S.filter (fun e : Edge n r => u ∈ e.1) := by
      ext e
      simp only [mem_inter, mem_filter, freeEdges, mem_univ, true_and]
      constructor
      · rintro ⟨heS, hnd⟩
        obtain ⟨x, hxe, hxB⟩ := not_disjoint_iff.1 hnd
        have hxu : x = u := by
          by_contra hxu
          exact hB3 x (hsubV e heS hxe) hxu hxB
        exact ⟨heS, hxu ▸ hxe⟩
      · rintro ⟨heS, hue⟩
        exact ⟨heS, not_disjoint_iff.2 ⟨u, hue, hB2⟩⟩
    refine mem_filter.2 ⟨hB1, ?_⟩
    show 1 ≤ (S ∩ freeEdges B).card ∧ ((S ∩ freeEdges B).card : ℝ) ≤ k
    rw [hEq, ← hD]
    exact ⟨hD1, hDk⟩

end Influence.Count

#print axioms Influence.Count.count
#print axioms Influence.Count.capture
