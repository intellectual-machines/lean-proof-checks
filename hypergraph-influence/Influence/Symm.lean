import Influence.Defs

/-!
Symmetry part of manuscript Lemma 3.1 (`Influence.StmtSymm`).
-/
open Finset BigOperators

namespace Influence.Symm
open Influence

section General
variable {J : Type} [Fintype J] [DecidableEq J]

lemma weight_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Cube J) : 0 ≤ weight p x := by
  unfold weight
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

lemma influence_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (g : Cube J → Bool) (i : J) :
    0 ≤ influence p g i := by
  unfold influence expect
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg (weight_nonneg hp0 hp1 x)
  dsimp only
  split_ifs <;> norm_num

lemma weight_comp (p : ℝ) (π : Equiv.Perm J) (x : Cube J) :
    weight p (fun j => x (π j)) = weight p x := by
  unfold weight
  exact Equiv.prod_comp π (fun j => if x j then p else 1 - p)

lemma update_comp (π : Equiv.Perm J) (x : Cube J) (i : J) (b : Bool) :
    Function.update (fun j => x (π j)) i b = fun j => Function.update x (π i) b (π j) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · have h' : π j ≠ π i := fun h' => h (π.injective h')
    rw [Function.update_of_ne h, Function.update_of_ne h']

/-- Influences are invariant along a coordinate permutation preserving the function. -/
lemma influence_perm (p : ℝ) (g : Cube J → Bool) (π : Equiv.Perm J)
    (hg : ∀ z : Cube J, g (fun j => z (π j)) = g z) (i : J) :
    influence p g (π i) = influence p g i := by
  unfold influence expect
  let E : Cube J ≃ Cube J :=
    ⟨fun x j => x (π j), fun x j => x (π.symm j),
      by intro x; funext j; simp, by intro x; funext j; simp⟩
  refine Eq.symm ((Equiv.sum_comp E (fun x => weight p x *
    if g (Function.update x i true) ≠ g (Function.update x i false) then (1 : ℝ) else 0)).symm.trans
    ?_)
  apply Finset.sum_congr rfl
  intro x _
  have h1 : ∀ b, g (Function.update (fun j => x (π j)) i b) = g (Function.update x (π i) b) := by
    intro b
    rw [update_comp]
    exact hg _
  show weight p (fun j => x (π j)) *
      (if g (Function.update (fun j => x (π j)) i true)
          ≠ g (Function.update (fun j => x (π j)) i false) then (1 : ℝ) else 0) = _
  rw [weight_comp, h1 true, h1 false]

end General

variable {n r : ℕ}

lemma mem_free {B : Finset (Fin n)} {e : Edge n r} :
    e ∈ (freeEdges B : Finset (Edge n r)) ↔ ¬ Disjoint e.1 B := by
  simp [freeEdges]

lemma mem_mapEdge {σ : Equiv.Perm (Fin n)} {e : Edge n r} {v : Fin n} :
    v ∈ (mapEdge σ e).1 ↔ ∃ x ∈ e.1, σ x = v := by
  unfold mapEdge
  exact Finset.mem_map

lemma mapEdge_inj (τ : Equiv.Perm (Fin n)) :
    Function.Injective (mapEdge τ : Edge n r → Edge n r) := by
  intro e e' h
  apply Subtype.ext
  exact Finset.map_injective τ.toEmbedding (congrArg Subtype.val h)

lemma mapEdge_fix (τ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (hτ : ∀ v, v ∉ B → τ v = v)
    (e : Edge n r) (he : e ∉ (freeEdges B : Finset (Edge n r))) : mapEdge τ e = e := by
  have hd : Disjoint e.1 B := by
    by_contra h
    exact he (mem_free.mpr h)
  apply Subtype.ext
  ext v
  rw [mem_mapEdge]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rw [hτ w (Finset.disjoint_left.mp hd hw)] at hwv
    rw [← hwv]; exact hw
  · intro hv
    exact ⟨v, hv, hτ v (Finset.disjoint_left.mp hd hv)⟩

lemma map_free {τ : Equiv.Perm (Fin n)} {B : Finset (Fin n)} (hτ : ∀ v, v ∉ B → τ v = v)
    {e : Edge n r} (he : e ∈ (freeEdges B : Finset (Edge n r))) :
    mapEdge τ e ∈ (freeEdges B : Finset (Edge n r)) := by
  rw [mem_free] at he ⊢
  obtain ⟨v, hv, hvB⟩ := Finset.not_disjoint_iff.mp he
  refine Finset.not_disjoint_iff.mpr ⟨τ v, mem_mapEdge.mpr ⟨v, hv, rfl⟩, ?_⟩
  by_contra hn
  have h1 : τ (τ v) = τ v := hτ _ hn
  have h2 : τ v = v := τ.injective h1
  exact hn (by rw [h2]; exact hvB)

/-- A vertex permutation supported in `B` preserves the influences of the restricted function. -/
lemma infl_map (p : ℝ) (f : Cube (Edge n r) → Bool) (hf : IsProperty f) (B : Finset (Fin n))
    (y : Cube (Edge n r)) (τ : Equiv.Perm (Fin n)) (hτ : ∀ v, v ∉ B → τ v = v)
    (i : (freeEdges B : Finset (Edge n r)))
    (hi : mapEdge τ i.1 ∈ (freeEdges B : Finset (Edge n r))) :
    influence p (restrict (freeEdges B) f y) ⟨mapEdge τ i.1, hi⟩
      = influence p (restrict (freeEdges B) f y) i := by
  let φ : ↥(freeEdges B : Finset (Edge n r)) → ↥(freeEdges B : Finset (Edge n r)) :=
    fun e => ⟨mapEdge τ e.1, map_free hτ e.2⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    exact Subtype.ext (mapEdge_inj τ (congrArg Subtype.val hab))
  let π : Equiv.Perm (freeEdges B : Finset (Edge n r)) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ)
  have hg : ∀ z : Cube (freeEdges B : Finset (Edge n r)),
      restrict (freeEdges B) f y (fun j => z (π j)) = restrict (freeEdges B) f y z := by
    intro z
    show f (merge (freeEdges B) (fun j => z (π j)) y) = f (merge (freeEdges B) z y)
    refine Eq.trans (congrArg f ?_) (hf τ (merge (freeEdges B) z y))
    funext e
    show merge (freeEdges B) (fun j => z (π j)) y e = merge (freeEdges B) z y (mapEdge τ e)
    by_cases he : e ∈ (freeEdges B : Finset (Edge n r))
    · have he' : mapEdge τ e ∈ (freeEdges B : Finset (Edge n r)) := map_free hτ he
      have h1 : merge (freeEdges B) (fun j => z (π j)) y e = z (π ⟨e, he⟩) := dif_pos he
      have h2 : merge (freeEdges B) z y (mapEdge τ e) = z ⟨mapEdge τ e, he'⟩ := dif_pos he'
      rw [h1, h2]
      rfl
    · rw [mapEdge_fix τ B hτ e he]
      have h1 : merge (freeEdges B) (fun j => z (π j)) y e = y e := dif_neg he
      have h2 : merge (freeEdges B) z y e = y e := dif_neg he
      rw [h1, h2]
  exact influence_perm p _ π hg i

lemma c_mem (e : Edge n r) {a c : Fin n} (ha : a ∈ e.1) :
    c ∈ (mapEdge (Equiv.swap a c) e).1 :=
  mem_mapEdge.mpr ⟨a, ha, Equiv.swap_apply_left a c⟩

lemma a_notMem (e : Edge n r) {a c : Fin n} (hc : c ∉ e.1) :
    a ∉ (mapEdge (Equiv.swap a c) e).1 := by
  intro h
  obtain ⟨x, hx, hxa⟩ := mem_mapEdge.mp h
  have hxc : x = c := by
    have := congrArg (Equiv.swap a c) hxa
    simpa using this
  exact hc (by rw [← hxc]; exact hx)

theorem symm : Influence.StmtSymm := by
  intro n r m hr hrm p hp0 hp1 f hf B hB y i
  obtain ⟨e, heF⟩ := i
  have hnd : ¬ Disjoint e.1 B := mem_free.mp heF
  obtain ⟨h, hh⟩ : ∃ h : Edge n r → ℝ, ∀ e', h e' =
      (if h' : e' ∈ (freeEdges B : Finset (Edge n r)) then
        influence p (restrict (freeEdges B) f y) ⟨e', h'⟩ else 0) :=
    ⟨fun e' => if h' : e' ∈ (freeEdges B : Finset (Edge n r)) then
        influence p (restrict (freeEdges B) f y) ⟨e', h'⟩ else 0, fun _ => rfl⟩
  have hh0 : ∀ e', 0 ≤ h e' := by
    intro e'
    rw [hh]
    split_ifs with h'
    · exact influence_nonneg hp0 hp1 _ _
    · exact le_rfl
  let ψ : Fin n × Fin n → Edge n r := fun q => mapEdge (Equiv.swap q.1 q.2) e
  let S : Finset (Fin n × Fin n) := (e.1 ∩ B) ×ˢ (B \ e.1)
  have hS : ∀ q ∈ S, q.1 ∈ e.1 ∧ q.1 ∈ B ∧ q.2 ∈ B ∧ q.2 ∉ e.1 := by
    intro q hq
    have hq' := Finset.mem_product.mp hq
    have h1 := Finset.mem_inter.mp hq'.1
    have h2 := Finset.mem_sdiff.mp hq'.2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  let O : Finset (Edge n r) := insert e (S.image ψ)
  have hOF : O ⊆ freeEdges B := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with he' | he'
    · rw [he']; exact heF
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he'
      obtain ⟨ha, haB, hcB, hc⟩ := hS q hq
      rw [← hqe]
      exact mem_free.mpr (Finset.not_disjoint_iff.mpr ⟨q.2, c_mem e ha, hcB⟩)
  have hOval : ∀ e' ∈ O, h e' = influence p (restrict (freeEdges B) f y) ⟨e, heF⟩ := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with he'' | he''
    · rw [he'', hh, dif_pos heF]
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he''
      obtain ⟨ha, haB, hcB, hc⟩ := hS q hq
      have hτ : ∀ v, v ∉ B → Equiv.swap q.1 q.2 v = v := by
        intro v hv
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (by rw [h]; exact haB))
          (fun h => hv (by rw [h]; exact hcB))
      have hmem : mapEdge (Equiv.swap q.1 q.2) e ∈ (freeEdges B : Finset (Edge n r)) :=
        hOF (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hq))
      have hqe' : e' = mapEdge (Equiv.swap q.1 q.2) e := hqe.symm
      rw [hqe', hh, dif_pos hmem]
      exact infl_map p f hf B y _ hτ ⟨e, heF⟩ hmem
  have hinj : Set.InjOn ψ (S : Set (Fin n × Fin n)) := by
    intro q hq q' hq' heq
    obtain ⟨ha, haB, hcB, hc⟩ := hS q (Finset.mem_coe.mp hq)
    obtain ⟨ha', haB', hcB', hc'⟩ := hS q' (Finset.mem_coe.mp hq')
    have heq' : (mapEdge (Equiv.swap q.1 q.2) e).1 = (mapEdge (Equiv.swap q'.1 q'.2) e).1 :=
      congrArg Subtype.val heq
    have h2 : q.2 = q'.2 := by
      have hc1 : q.2 ∈ (mapEdge (Equiv.swap q'.1 q'.2) e).1 := by
        rw [← heq']; exact c_mem e ha
      obtain ⟨x, hx, hxc⟩ := mem_mapEdge.mp hc1
      by_cases hxa : x = q'.1
      · rw [hxa, Equiv.swap_apply_left] at hxc
        exact hxc.symm
      · have hxc' : x ≠ q'.2 := fun h => hc' (by rw [← h]; exact hx)
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxc'] at hxc
        exact absurd (by rw [← hxc]; exact hx) hc
    have h1 : q.1 = q'.1 := by
      by_contra hne
      have hne2 : q.1 ≠ q'.2 := fun h => hc' (by rw [← h]; exact ha)
      have hmem : q.1 ∈ (mapEdge (Equiv.swap q'.1 q'.2) e).1 :=
        mem_mapEdge.mpr ⟨q.1, ha, Equiv.swap_apply_of_ne_of_ne hne hne2⟩
      exact a_notMem e hc (by rw [heq']; exact hmem)
    exact Prod.ext h1 h2
  have heO : e ∉ S.image ψ := by
    intro he
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp he
    obtain ⟨ha, haB, hcB, hc⟩ := hS q hq
    have hmem : q.2 ∈ (mapEdge (Equiv.swap q.1 q.2) e).1 := c_mem e ha
    have hqe' : (mapEdge (Equiv.swap q.1 q.2) e).1 = e.1 := congrArg Subtype.val hqe
    rw [hqe'] at hmem
    exact hc hmem
  have hcard : m ≤ O.card := by
    have h1 : O.card = S.card + 1 := by
      show (insert e (S.image ψ)).card = S.card + 1
      rw [Finset.card_insert_of_notMem heO, Finset.card_image_of_injOn hinj]
    have h2 : S.card = (e.1 ∩ B).card * (B \ e.1).card := Finset.card_product _ _
    have h3 : (B \ e.1).card + (e.1 ∩ B).card = m := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hB]
    have h4 : 1 ≤ (e.1 ∩ B).card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
      exact hnd
    have h5 : (e.1 ∩ B).card ≤ r :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq e.2)
    rw [h1, h2]
    obtain ⟨j, hj⟩ : ∃ j, (e.1 ∩ B).card = j + 1 := ⟨(e.1 ∩ B).card - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, (B \ e.1).card = k + 1 := ⟨(B \ e.1).card - 1, by omega⟩
    rw [hj, hk]
    rw [hj, hk] at h3
    nlinarith [Nat.zero_le (j * k)]
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [le_div_iff₀ hm]
  have hsum : ∑ e' ∈ O, h e'
      = O.card * influence p (restrict (freeEdges B) f y) ⟨e, heF⟩ := by
    rw [Finset.sum_congr rfl hOval, Finset.sum_const, nsmul_eq_mul]
  have htot : totalInfluence p (restrict (freeEdges B) f y) = ∑ e' ∈ freeEdges B, h e' := by
    unfold totalInfluence
    rw [← Finset.sum_coe_sort (freeEdges B) h]
    apply Finset.sum_congr rfl
    intro i' _
    rw [hh, dif_pos i'.2]
  have hle : ∑ e' ∈ O, h e' ≤ ∑ e' ∈ freeEdges B, h e' :=
    Finset.sum_le_sum_of_subset_of_nonneg hOF (fun e' _ _ => hh0 e')
  have hc' : (m : ℝ) ≤ O.card := by exact_mod_cast hcard
  have hi0 := influence_nonneg hp0 hp1 (restrict (freeEdges B) f y) ⟨e, heF⟩
  rw [hsum] at hle
  rw [htot]
  linarith [mul_le_mul_of_nonneg_right hc' hi0]

end Influence.Symm

#print axioms Influence.Symm.symm
