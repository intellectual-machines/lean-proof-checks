import Influence.Defs

/-!
Fixed-block part of manuscript Lemma 3.1 (`StmtRestrict`): Lemma 2.1 applied to every
restriction `f_y`, averaged over the outside assignment.

Only the outside coordinates of `y` matter, so the average is taken over the cube on the
complement subtype `Out F`.
-/
open Finset BigOperators

namespace Influence.Restrict

open Influence

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The coordinates outside `F`. -/
abbrev Out (F : Finset J) : Type := {j : J // j ∉ F}

/-- Extend an outside assignment to all of `J` (the value on `F` is irrelevant). -/
def ext (F : Finset J) (u : Cube (Out F)) : Cube J :=
  fun j => if h : j ∈ F then false else u ⟨j, h⟩

theorem merge_in (F : Finset J) (z : Cube F) (y : Cube J) (i : F) :
    merge F z y i.1 = z i := by
  show (if h : i.1 ∈ F then z ⟨i.1, h⟩ else y i.1) = z i
  rw [dif_pos i.2]

theorem merge_out (F : Finset J) (z : Cube F) (u : Cube (Out F)) (i : Out F) :
    merge F z (ext F u) i.1 = u i := by
  show (if h : i.1 ∈ F then z ⟨i.1, h⟩ else ext F u i.1) = u i
  rw [dif_neg i.2]
  show (if h : i.1 ∈ F then false else u ⟨i.1, h⟩) = u i
  rw [dif_neg i.2]

/-- The cube splits as inside times outside. -/
def cubeEquiv (F : Finset J) : Cube J ≃ Cube F × Cube (Out F) where
  toFun y := (fun i => y i.1, fun i => y i.1)
  invFun zu := merge F zu.1 (ext F zu.2)
  left_inv y := by
    funext j
    by_cases h : j ∈ F
    · exact merge_in F _ _ ⟨j, h⟩
    · exact merge_out F _ _ ⟨j, h⟩
  right_inv zu :=
    Prod.ext (funext fun i => merge_in F _ _ i) (funext fun i => merge_out F _ _ i)

theorem sum_split (F : Finset J) (H : Cube J → ℝ) :
    ∑ y, H y = ∑ u : Cube (Out F), ∑ z : Cube F, H (merge F z (ext F u)) := by
  calc ∑ y, H y = ∑ zu : Cube F × Cube (Out F), H ((cubeEquiv F).symm zu) :=
        ((cubeEquiv F).symm.sum_comp H).symm
    _ = _ := Fintype.sum_prod_type_right
        (fun zu : Cube F × Cube (Out F) => H ((cubeEquiv F).symm zu))

theorem weight_split (p : ℝ) (F : Finset J) (z : Cube F) (u : Cube (Out F)) :
    weight p (merge F z (ext F u)) = weight p z * weight p u := by
  unfold weight
  have h1 : ∏ j ∈ F, (if merge F z (ext F u) j then p else 1 - p)
      = ∏ i : F, (if z i then p else 1 - p) := by
    rw [← Finset.prod_coe_sort F]
    exact Finset.prod_congr rfl fun i _ => by rw [merge_in]
  have h2 : ∏ j ∈ Fᶜ, (if merge F z (ext F u) j then p else 1 - p)
      = ∏ i : Out F, (if u i then p else 1 - p) :=
    (Finset.prod_subtype Fᶜ (p := fun j => j ∉ F) (fun x => Finset.mem_compl) _).trans
      (Finset.prod_congr rfl fun i _ => by rw [merge_out])
  rw [← Finset.prod_mul_prod_compl F, h1, h2]

theorem weight_nonneg {K : Type} [Fintype K] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (x : Cube K) : 0 ≤ weight p x := by
  unfold weight
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem chi_split (p : ℝ) (F S : Finset J) (z : Cube F) (u : Cube (Out F)) :
    chi p S (merge F z (ext F u))
      = chi p (S.subtype (fun j => j ∈ F)) z * chi p (S.subtype (fun j => j ∉ F)) u := by
  unfold chi
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => j ∈ F)]
  congr 1
  · rw [← Finset.prod_subtype_eq_prod_filter]
    exact Finset.prod_congr rfl fun i _ => by rw [merge_in]
  · rw [← Finset.prod_subtype_eq_prod_filter]
    exact Finset.prod_congr rfl fun i _ => by rw [merge_out]

theorem update_merge (F : Finset J) (z : Cube F) (y : Cube J) (i : F) (b : Bool) :
    Function.update (merge F z y) i.1 b = merge F (Function.update z i b) y := by
  funext j
  by_cases hj : j ∈ F
  · by_cases hji : j = i.1
    · subst hji
      rw [Function.update_self, merge_in, Function.update_self]
    · rw [Function.update_of_ne hji]
      simp only [merge, dif_pos hj]
      rw [Function.update_of_ne]
      intro h
      exact hji (congrArg Subtype.val h)
  · have hji : j ≠ i.1 := fun h => hj (h ▸ i.2)
    rw [Function.update_of_ne hji]
    simp only [merge, dif_neg hj]

/-- A coefficient of `f` is an outside coefficient of an inside coefficient of `f_u`. -/
theorem coef_split (p : ℝ) (f : Cube J → Bool) (F S : Finset J) :
    coef p (val f) S
      = coef p (fun u : Cube (Out F) => coef p (val (restrict F f (ext F u)))
          (S.subtype (fun j => j ∈ F))) (S.subtype (fun j => j ∉ F)) := by
  unfold coef expect
  beta_reduce
  rw [sum_split F]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split, chi_split]
  have hv : val (restrict F f (ext F u)) z = val f (merge F z (ext F u)) := rfl
  rw [hv]
  ring

theorem influence_split (p : ℝ) (f : Cube J → Bool) (F : Finset J) (i : F) :
    influence p f i.1
      = expect p (fun u : Cube (Out F) => influence p (restrict F f (ext F u)) i) := by
  unfold influence expect
  beta_reduce
  rw [sum_split F]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split, update_merge, update_merge]
  exact (by intros; ring : ∀ a b c : ℝ, a * b * c = b * (a * c)) _ _ _

theorem total_split (p : ℝ) (f : Cube J → Bool) (F : Finset J) :
    expect p (fun u : Cube (Out F) => totalInfluence p (restrict F f (ext F u)))
      = ∑ e ∈ F, influence p f e := by
  calc expect p (fun u : Cube (Out F) => totalInfluence p (restrict F f (ext F u)))
      = ∑ i : F, expect p (fun u : Cube (Out F) =>
          influence p (restrict F f (ext F u)) i) := by
        unfold totalInfluence expect
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : F, influence p f i.1 :=
        Finset.sum_congr rfl fun i _ => (influence_split p f F i).symm
    _ = ∑ e ∈ F, influence p f e := Finset.sum_coe_sort F (fun e => influence p f e)

/-- A subset of `J` is a subset of `F` together with a subset of the complement. -/
def split (F : Finset J) : Finset J ≃ Finset F × Finset (Out F) where
  toFun S := (S.subtype (fun j => j ∈ F), S.subtype (fun j => j ∉ F))
  invFun AD :=
    AD.1.map (Function.Embedding.subtype _) ∪ AD.2.map (Function.Embedding.subtype _)
  left_inv S := by
    ext j
    by_cases h : j ∈ F <;> simp [h]
  right_inv AD := by
    refine Prod.ext ?_ ?_
    · ext ⟨j, hj⟩
      simp [hj]
    · ext ⟨j, hj⟩
      simp [hj]

/-- Averaged orthonormality, regrouped by `A = S ∩ F`. -/
theorem mass_regroup (hP : StmtParseval) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (f : Cube J → Bool) (F : Finset J) (c : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset J)).filter
        (fun S => 1 ≤ (S ∩ F).card ∧ ((S ∩ F).card : ℝ) ≤ c), coef p (val f) S ^ 2
      = expect p (fun u : Cube (Out F) =>
          ∑ A ∈ (Finset.univ : Finset (Finset F)).filter
            (fun A => 1 ≤ A.card ∧ (A.card : ℝ) ≤ c),
            coef p (val (restrict F f (ext F u))) A ^ 2) := by
  have hu : ∀ u : Cube (Out F), weight p u * ∑ A ∈ (Finset.univ : Finset (Finset F)).filter
            (fun A => 1 ≤ A.card ∧ (A.card : ℝ) ≤ c),
            coef p (val (restrict F f (ext F u))) A ^ 2
        = ∑ A : Finset F, if 1 ≤ A.card ∧ (A.card : ℝ) ≤ c then
            weight p u * coef p (val (restrict F f (ext F u))) A ^ 2 else 0 := by
    intro u
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_filter]
  calc ∑ S : Finset J,
        (if 1 ≤ (S ∩ F).card ∧ ((S ∩ F).card : ℝ) ≤ c then coef p (val f) S ^ 2 else 0)
      = ∑ AD : Finset F × Finset (Out F), (if 1 ≤ AD.1.card ∧ (AD.1.card : ℝ) ≤ c then
          coef p (fun u : Cube (Out F) => coef p (val (restrict F f (ext F u))) AD.1) AD.2 ^ 2
          else 0) := by
        refine Fintype.sum_equiv (split F) _ _ fun S => ?_
        have h1 : (split F S).1 = S.subtype (fun j => j ∈ F) := rfl
        have h2 : (split F S).2 = S.subtype (fun j => j ∉ F) := rfl
        beta_reduce
        rw [h1, h2, Finset.card_subtype, Finset.filter_mem_eq_inter, ← coef_split]
    _ = ∑ A : Finset F, ∑ D : Finset (Out F), (if 1 ≤ A.card ∧ (A.card : ℝ) ≤ c then
          coef p (fun u : Cube (Out F) => coef p (val (restrict F f (ext F u))) A) D ^ 2
          else 0) := Fintype.sum_prod_type _
    _ = ∑ A : Finset F, (if 1 ≤ A.card ∧ (A.card : ℝ) ≤ c then
          expect p (fun u : Cube (Out F) => coef p (val (restrict F f (ext F u))) A ^ 2)
          else 0) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with h
        · exact hP (Out F) p hp0 hp1 _
        · simp
    _ = _ := by
        unfold expect
        beta_reduce
        simp only [hu]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with h
        · rfl
        · simp

/-- Fixed-block part of manuscript Lemma 3.1. -/
theorem restrict_bound (hL : Influence.StmtLow) (hP : Influence.StmtParseval) :
    Influence.StmtRestrict := by
  intro J _ _ p hp0 hp1 m hm f F hinf
  refine le_trans (le_of_eq (mass_regroup hP p hp0 hp1 f F _)) ?_
  rw [← total_split p f F]
  unfold expect
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have h := hL (↥F) p hp0 hp1 m hm (restrict F f (ext F u)) (hinf (ext F u))
  calc _ ≤ weight p u * (m ^ (-(1 / 4) : ℝ) * totalInfluence p (restrict F f (ext F u))) :=
        mul_le_mul_of_nonneg_left h (weight_nonneg p hp0 hp1 u)
    _ = _ := by ring

end Influence.Restrict

#print axioms Influence.Restrict.restrict_bound
