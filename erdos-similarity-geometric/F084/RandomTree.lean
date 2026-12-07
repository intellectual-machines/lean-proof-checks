/-
Family 084, Section 4 and Lemma 5.1: the probabilistic side of the random construction.
All probabilities are finite weighted sums over the recursive table type `Par.Om`.
-/
import F084.Tree

namespace F084

open Finset
open scoped Classical

noncomputable section

/-- Factor `1 - γ` for a hit, `1` for a miss. -/
def tst (γ : ℝ) : Bool → ℝ
  | true => 1 - γ
  | false => 1

@[simp] theorem tst_true (γ : ℝ) : tst γ true = 1 - γ := rfl
@[simp] theorem tst_false (γ : ℝ) : tst γ false = 1 := rfl

namespace Par

variable (P : Par)

/-- Product weight: selector entries are fair bits, terminal entries are `p`-biased bits. -/
def wO : (h : ℕ) → P.Om h → ℝ
  | 0, T => wT P.p (show P.Tab from T)
  | h + 1, ω => (∏ j, wT (1 / 2) (ω.1 j)) * ∏ i, wO h (ω.2 i)

theorem wO_nonneg (hP : P.Ok) : ∀ (h : ℕ) (ω : P.Om h), 0 ≤ P.wO h ω
  | 0, T => wT_nonneg hP.p0.le hP.p1.le _
  | h + 1, ω => mul_nonneg
      (Finset.prod_nonneg fun _ _ => wT_nonneg (by norm_num) (by norm_num) _)
      (Finset.prod_nonneg fun i _ => wO_nonneg hP h _)

theorem sum_Om_succ (h : ℕ) (f : P.Om (h + 1) → ℝ) :
    ∑ ω, f ω = ∑ S : Fin P.m → P.Tab, ∑ sub : Fin (P.m + 1) → P.Om h, f (S, sub) :=
  Fintype.sum_prod_type f

theorem Ex_succ (h : ℕ) (f : P.Om (h + 1) → ℝ) :
    ∑ ω, P.wO (h + 1) ω * f ω
      = ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
          ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) * f (S, sub) := by
  rw [sum_Om_succ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun sub _ => ?_)
  show (∏ j, wT (1 / 2) (S j)) * (∏ i, P.wO h (sub i)) * f (S, sub) = _
  ring

theorem Ex_succ' (h : ℕ) (f : P.Om (h + 1) → ℝ) :
    ∑ ω, P.wO (h + 1) ω * f ω
      = ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
          ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) * f (S, sub) := by
  rw [sum_Om_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun sub _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  show (∏ j, wT (1 / 2) (S j)) * (∏ i, P.wO h (sub i)) * f (S, sub) = _
  ring

theorem sum_wS : ∑ S : Fin P.m → P.Tab, ∏ j, wT (1 / 2 : ℝ) (S j) = 1 :=
  pi_weight_sum (fun T : P.Tab => wT (1 / 2 : ℝ) T) (sum_wT _)

theorem sum_wO : ∀ h : ℕ, ∑ ω, P.wO h ω = 1
  | 0 => sum_wT P.p
  | h + 1 => by
    have h1 := P.Ex_succ h (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, pi_weight_sum (P.wO h) (sum_wO h)]
    simp only [mul_one]
    exact P.sum_wS

/-- Distinct keys below the common resolution have distinct addresses. -/
theorem fk_inj (hP : P.Ok) {c : ℕ} (hc : c ≤ P.B) (z z' : ℝ)
    (h : P.fk (key (P.G c) z) = P.fk (key (P.G c) z')) : key (P.G c) z = key (P.G c) z' := by
  have hlt : ∀ z, key (P.G c) z < P.N := fun z =>
    lt_of_lt_of_le (key_lt (gridN_pos _ _) z) (by rw [hP.hN]; exact gridN_le hP.q0 hP.q1 hc)
  have h1 : key (P.G c) z % P.N = key (P.G c) z' % P.N := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at h1

/-- Lemma 4.3, terminal part (and Lemma 4.1): for test points with pairwise distinct keys at the
entering grid, the hit indicators in a subtree behave like independent `p`-biased bits. -/
theorem Ex_prod_mem (hP : P.Ok) : ∀ (h c : ℕ), c + P.τ h ≤ P.B → ∀ (I : Finset ℕ) (y : ℕ → ℝ),
    Set.InjOn (fun n => key (P.G c) (y n)) (I : Set ℕ) → ∀ γ : ℝ,
    ∑ ω, P.wO h ω * ∏ n ∈ I, tst γ (P.mem h c ω (y n)) = (1 - γ * P.p) ^ I.card := by
  intro h
  induction h with
  | zero =>
    intro c hc I y hinj γ
    have hinj' : Set.InjOn (fun n => P.fk (key (P.G c) (y n))) (I : Set ℕ) :=
      fun n hn n' hn' hk => hinj hn hn' (P.fk_inj hP (by omega) _ _ hk)
    have h1 := table_prod P.p I (fun n => P.fk (key (P.G c) (y n))) hinj' (fun _ b => tst γ b)
    refine (show _ = _ from h1).trans ?_
    simp only [tst_true, tst_false, Finset.prod_const]
    congr 1
    ring
  | succ h ih =>
    intro c hc I y hinj γ
    rw [Ex_succ]
    have hinner : ∀ S : Fin P.m → P.Tab,
        ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
          ∏ n ∈ I, tst γ (P.mem (h + 1) c ((S, sub) : P.Om (h + 1)) (y n))
        = (1 - γ * P.p) ^ I.card := by
      intro S
      have h1 : ∀ sub : Fin (P.m + 1) → P.Om h,
          ∏ n ∈ I, tst γ (P.mem (h + 1) c ((S, sub) : P.Om (h + 1)) (y n))
          = ∏ i : Fin (P.m + 1), ∏ n ∈ I with P.ch h c S (y n) = i,
              tst γ (P.mem h (P.E h c i) (sub i) (y n)) := by
        intro sub
        rw [← Finset.prod_fiberwise I (fun n => P.ch h c S (y n))
          (fun n => tst γ (P.mem (h + 1) c ((S, sub) : P.Om (h + 1)) (y n)))]
        refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun n hn => ?_))
        have hi := (Finset.mem_filter.mp hn).2
        show tst γ (P.mem h (P.E h c (P.ch h c S (y n))) (sub (P.ch h c S (y n))) (y n)) = _
        rw [hi]
      have h2 : ∀ i : Fin (P.m + 1),
          ∑ ω, P.wO h ω * ∏ n ∈ I with P.ch h c S (y n) = i,
              tst γ (P.mem h (P.E h c i) ω (y n))
          = (1 - γ * P.p) ^ (I.filter (fun n => P.ch h c S (y n) = i)).card := by
        intro i
        refine ih (P.E h c i) ?_ _ y ?_ γ
        · have := P.E_le h c (Nat.lt_succ_iff.mp i.is_lt)
          omega
        · intro n hn n' hn' hk
          exact hinj (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).1)
            (key_eq_of_fine (gridN_mono hP.q0 hP.q1 (P.c_le_E h c i)) (gridN_pos _ _) hk)
      calc ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
            ∏ n ∈ I, tst γ (P.mem (h + 1) c ((S, sub) : P.Om (h + 1)) (y n))
          = ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
              ∏ i : Fin (P.m + 1), ∏ n ∈ I with P.ch h c S (y n) = i,
                tst γ (P.mem h (P.E h c i) (sub i) (y n)) :=
            Finset.sum_congr rfl (fun sub _ => by rw [h1 sub])
        _ = ∏ i : Fin (P.m + 1), ∑ ω, P.wO h ω * ∏ n ∈ I with P.ch h c S (y n) = i,
              tst γ (P.mem h (P.E h c i) ω (y n)) :=
            pi_prod (P.wO h) (fun i ω => ∏ n ∈ I with P.ch h c S (y n) = i,
              tst γ (P.mem h (P.E h c i) ω (y n)))
        _ = ∏ i : Fin (P.m + 1),
              (1 - γ * P.p) ^ (I.filter (fun n => P.ch h c S (y n) = i)).card :=
            Finset.prod_congr rfl (fun i _ => h2 i)
        _ = (1 - γ * P.p) ^ I.card := by
            rw [Finset.prod_pow_eq_pow_sum]
            congr 1
            exact (Finset.card_eq_sum_card_fiberwise (f := fun n => P.ch h c S (y n))
              (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm
    calc ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
          ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
            ∏ n ∈ I, tst γ (P.mem (h + 1) c ((S, sub) : P.Om (h + 1)) (y n))
        = ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) * (1 - γ * P.p) ^ I.card :=
          Finset.sum_congr rfl (fun S _ => by rw [hinner S])
      _ = (1 - γ * P.p) ^ I.card := by
          rw [← Finset.sum_mul, P.sum_wS, one_mul]

/-- Lemma 4.1: every point is selected with probability `p`. -/
theorem Ex_mem (hP : P.Ok) (h c : ℕ) (hc : c + P.τ h ≤ P.B) (z : ℝ) :
    ∑ ω, P.wO h ω * (if P.mem h c ω z = true then (1 : ℝ) else 0) = P.p := by
  have h1 := P.Ex_prod_mem hP h c hc {0} (fun _ => z) (by simp) 1
  simp only [Finset.prod_singleton, Finset.card_singleton, pow_one, one_mul] at h1
  have h2 : ∀ ω, P.wO h ω * (if P.mem h c ω z = true then (1 : ℝ) else 0)
      = P.wO h ω - P.wO h ω * tst 1 (P.mem h c ω z) := by
    intro ω
    cases P.mem h c ω z <;> simp
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, P.sum_wO, h1]
  ring

/-- Lemma 3.3 for one window. -/
theorem sep_window (hP : P.Ok) (h c : ℕ) (hc0 : P.c0 ≤ c) (j : ℕ) (x : ℝ) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
      key (P.G (P.E h c j)) (x + t * P.q ^ n) ≠ key (P.G (P.E h c j)) x) ∧
    Set.InjOn (fun n => key (P.G (P.E h c j)) (x + t * P.q ^ n))
      (Finset.Ioc (P.L h c j) (P.E h c j) : Set ℕ) := by
  have hgrid : cq P.q * (P.q⁻¹) ^ (P.E h c j) ≤ ((P.G (P.E h c j) : ℕ) : ℝ) := gridN_lower _ _
  have hW : ∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j), P.c0 ≤ n ∧ n ≤ P.E h c j := by
    intro n hn
    have h1 := Finset.mem_Ioc.mp hn
    have h2 := P.c_le_L h c j
    omega
  refine ⟨fun n hn => sep_center hP.q0 hP.q1 hP.hc0 hgrid x ht1 ht2 (hW n hn).1 (hW n hn).2, ?_⟩
  intro n hn n' hn' hk
  have hn := hW n (Finset.mem_coe.mp hn)
  have hn' := hW n' (Finset.mem_coe.mp hn')
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact sep_pair hP.q0 hP.q1 hP.hc0 hgrid x ht1 ht2 hn.1 hlt hn'.2 hk
  · exact sep_pair hP.q0 hP.q1 hP.hc0 hgrid x ht1 ht2 hn'.1 hgt hn.2 hk.symm

/-- Indicator, for one sibling edge `j`, that the centre is rejected and all tests in the window
of `j` fail, as a function of the selector table of `j` and the tables below it. -/
def Psi (h c : ℕ) (x t : ℝ) (j : Fin P.m) (T : P.Tab) (ω' : P.Om h) : ℝ :=
  (if T (P.fk (key (P.G (P.E h c j)) x)) = false then 1 else 0) *
  ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
    (if ¬ (T (P.fk (key (P.G (P.E h c j)) (x + t * P.q ^ n))) = true ∧
        P.mem h (P.E h c j) ω' (x + t * P.q ^ n) = true) then 1 else 0)

theorem ind_eq_prod_Psi (h c : ℕ) (x t : ℝ) (S : Fin P.m → P.Tab)
    (sub : Fin (P.m + 1) → P.Om h) :
    (if P.ch h c S x = Fin.last P.m ∧ P.AllFail h c ((S, sub) : P.Om (h + 1)) x t
      then (1 : ℝ) else 0) = ∏ j : Fin P.m, P.Psi h c x t j (S j) (sub j.castSucc) := by
  by_cases hC : P.ch h c S x = Fin.last P.m ∧ P.AllFail h c ((S, sub) : P.Om (h + 1)) x t
  · rw [if_pos hC]
    symm
    refine Finset.prod_eq_one (fun j _ => ?_)
    unfold Psi
    have hs : S j (P.fk (key (P.G (P.E h c j)) x)) = false := firstTrue_eq_last.mp hC.1 j
    rw [if_pos hs, one_mul]
    exact Finset.prod_eq_one (fun n hn => if_pos (hC.2 j n hn))
  · rw [if_neg hC]
    symm
    by_cases hl : P.ch h c S x = Fin.last P.m
    · have hA : ¬ P.AllFail h c ((S, sub) : P.Om (h + 1)) x t := fun hh => hC ⟨hl, hh⟩
      unfold AllFail at hA
      push Not at hA
      obtain ⟨j, n, hn, hB⟩ := hA
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold Psi
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hn ?_)
      exact if_neg (not_not.mpr hB)
    · obtain ⟨j, hj⟩ := not_forall.mp (fun hh => hl (firstTrue_eq_last.mpr hh))
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold Psi
      refine mul_eq_zero_of_left ?_ _
      exact if_neg hj

/-- Lemma 4.3, selector part for one sibling edge: averaging over the selector table of edge `j`. -/
theorem default_factor (hP : P.Ok) (h c : ℕ) (hc0 : P.c0 ≤ c) (hc : c + P.τ (h + 1) ≤ P.B)
    (x : ℝ) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (j : Fin P.m) (ω' : P.Om h) :
    ∑ T : P.Tab, wT (1 / 2) T * P.Psi h c x t j T ω'
      = 1 / 2 * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
          tst (1 / 2) (P.mem h (P.E h c j) ω' (x + t * P.q ^ n)) := by
  have hE : P.E h c j ≤ P.B := by
    have := P.E_le h c (le_of_lt j.is_lt)
    omega
  obtain ⟨hsep1, hsep2⟩ := P.sep_window hP h c hc0 j x ht1 ht2
  let a : Option ℕ → Fin P.N := fun o =>
    o.elim (P.fk (key (P.G (P.E h c j)) x)) (fun n => P.fk (key (P.G (P.E h c j)) (x + t * P.q ^ n)))
  let f : Option ℕ → Bool → ℝ := fun o b =>
    o.elim (if b = false then (1 : ℝ) else 0)
      (fun n => if ¬ (b = true ∧ P.mem h (P.E h c j) ω' (x + t * P.q ^ n) = true) then 1 else 0)
  have ha : Set.InjOn a (Finset.insertNone (Finset.Ioc (P.L h c j) (P.E h c j)) : Set (Option ℕ)) := by
    intro o ho o' ho' heq
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some n' =>
        exfalso
        have hn' := Finset.some_mem_insertNone.mp (Finset.mem_coe.mp ho')
        exact hsep1 n' hn' (P.fk_inj hP hE _ _ heq).symm
    | some n =>
      cases o' with
      | none =>
        exfalso
        have hn := Finset.some_mem_insertNone.mp (Finset.mem_coe.mp ho)
        exact hsep1 n hn (P.fk_inj hP hE _ _ heq)
      | some n' =>
        have hn := Finset.some_mem_insertNone.mp (Finset.mem_coe.mp ho)
        have hn' := Finset.some_mem_insertNone.mp (Finset.mem_coe.mp ho')
        exact congrArg some (hsep2 (Finset.mem_coe.mpr hn) (Finset.mem_coe.mpr hn')
          (P.fk_inj hP hE _ _ heq))
  have key := table_prod (1 / 2 : ℝ) (Finset.insertNone (Finset.Ioc (P.L h c j) (P.E h c j))) a ha f
  simp only [Finset.prod_insertNone] at key
  refine (show _ = _ from key).trans ?_
  congr 1
  · show (1 / 2 * (if true = false then (1 : ℝ) else 0)
      + (1 - 1 / 2) * (if false = false then (1 : ℝ) else 0) : ℝ) = 1 / 2
    norm_num
  · refine Finset.prod_congr rfl (fun n _ => ?_)
    show (1 / 2 * (if ¬ (true = true ∧ P.mem h (P.E h c j) ω' (x + t * P.q ^ n) = true)
        then (1 : ℝ) else 0)
      + (1 - 1 / 2) * (if ¬ (false = true ∧ P.mem h (P.E h c j) ω' (x + t * P.q ^ n) = true)
        then (1 : ℝ) else 0) : ℝ) = _
    cases P.mem h (P.E h c j) ω' (x + t * P.q ^ n) <;> simp

/-- Lemma 4.3: at a fixed scale, the probability that the centre takes the default child at the
root and every local test fails. -/
theorem default_bound (hP : P.Ok) (h c : ℕ) (hc0 : P.c0 ≤ c) (hc : c + P.τ (h + 1) ≤ P.B)
    (x : ℝ) {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    ∑ ω, P.wO (h + 1) ω *
      (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t then (1 : ℝ) else 0)
      = (1 / 2) ^ P.m * ((1 - P.p / 2) ^ P.r h) ^ P.m := by
  rw [Ex_succ']
  calc ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
        ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
          (if P.ch h c S x = Fin.last P.m ∧ P.AllFail h c ((S, sub) : P.Om (h + 1)) x t
            then (1 : ℝ) else 0)
      = ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
          ∏ j : Fin P.m, (1 / 2 * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            tst (1 / 2) (P.mem h (P.E h c j) (sub j.castSucc) (x + t * P.q ^ n))) := by
        refine Finset.sum_congr rfl (fun sub _ => ?_)
        congr 1
        calc ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
              (if P.ch h c S x = Fin.last P.m ∧ P.AllFail h c ((S, sub) : P.Om (h + 1)) x t
                then (1 : ℝ) else 0)
            = ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
                ∏ j : Fin P.m, P.Psi h c x t j (S j) (sub j.castSucc) :=
              Finset.sum_congr rfl (fun S _ => by rw [P.ind_eq_prod_Psi h c x t S sub])
          _ = ∏ j : Fin P.m, ∑ T : P.Tab, wT (1 / 2) T * P.Psi h c x t j T (sub j.castSucc) :=
              pi_prod (fun T : P.Tab => wT (1 / 2 : ℝ) T)
                (fun j T => P.Psi h c x t j T (sub j.castSucc))
          _ = _ := Finset.prod_congr rfl
              (fun j _ => P.default_factor hP h c hc0 hc x ht1 ht2 j (sub j.castSucc))
    _ = ∏ j : Fin P.m, ∑ ω, P.wO h ω * (1 / 2 * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            tst (1 / 2) (P.mem h (P.E h c j) ω (x + t * P.q ^ n))) :=
        pi_prod_castSucc (P.wO h) (P.sum_wO h)
          (fun (j : Fin P.m) ω => 1 / 2 * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            tst (1 / 2) (P.mem h (P.E h c j) ω (x + t * P.q ^ n)))
    _ = ∏ _j : Fin P.m, (1 / 2 * (1 - P.p / 2) ^ P.r h) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hEB : P.E h c j + P.τ h ≤ P.B := by
          have := P.E_le h c (le_of_lt j.is_lt)
          omega
        have h1 := P.Ex_prod_mem hP h (P.E h c j) hEB (Finset.Ioc (P.L h c j) (P.E h c j))
          (fun n => x + t * P.q ^ n) (P.sep_window hP h c hc0 j x ht1 ht2).2 (1 / 2)
        have hcard : (Finset.Ioc (P.L h c j) (P.E h c j)).card = P.r h := by
          rw [Nat.card_Ioc]; unfold E; omega
        rw [hcard] at h1
        have h2 : ∀ ω : P.Om h, P.wO h ω * (1 / 2 * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            tst (1 / 2) (P.mem h (P.E h c j) ω (x + t * P.q ^ n)))
            = 1 / 2 * (P.wO h ω * ∏ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
              tst (1 / 2) (P.mem h (P.E h c j) ω (x + t * P.q ^ n))) := fun ω => by ring
        rw [Finset.sum_congr rfl (fun ω _ => h2 ω), ← Finset.mul_sum, h1]
        congr 2
        ring
    _ = (1 / 2) ^ P.m * ((1 - P.p / 2) ^ P.r h) ^ P.m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

/-- Probability that the centre takes the default child at the root: equation (4.3), one level. -/
theorem sum_wS_last (h c : ℕ) (x : ℝ) :
    ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
      (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0) = (1 / 2) ^ P.m := by
  have e : ∀ S : Fin P.m → P.Tab, (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0)
      = ∏ j : Fin P.m, (if S j (P.fk (key (P.G (P.E h c j)) x)) = false then (1 : ℝ) else 0) := by
    intro S
    by_cases hl : P.ch h c S x = Fin.last P.m
    · rw [if_pos hl]
      symm
      exact Finset.prod_eq_one (fun j _ => if_pos (firstTrue_eq_last.mp hl j))
    · rw [if_neg hl]
      symm
      obtain ⟨j, hj⟩ := not_forall.mp (fun hh => hl (firstTrue_eq_last.mpr hh))
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have e2 : ∀ k : Fin P.N,
      ∑ T : P.Tab, wT (1 / 2) T * (if T k = false then (1 : ℝ) else 0) = 1 / 2 := by
    intro k
    have h1 := table_prod (1 / 2 : ℝ) ({()} : Finset Unit) (fun _ => k)
      (fun _ _ _ _ _ => rfl) (fun _ b => if b = false then (1 : ℝ) else 0)
    simp only [Finset.prod_singleton] at h1
    refine (show _ = _ from h1).trans ?_
    norm_num
  calc ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
        (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0)
      = ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
          ∏ j : Fin P.m, (if S j (P.fk (key (P.G (P.E h c j)) x)) = false then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun S _ => by rw [e S])
    _ = ∏ j : Fin P.m, ∑ T : P.Tab, wT (1 / 2) T *
          (if T (P.fk (key (P.G (P.E h c j)) x)) = false then (1 : ℝ) else 0) :=
        pi_prod (fun T : P.Tab => wT (1 / 2 : ℝ) T)
          (fun (j : Fin P.m) T => if T (P.fk (key (P.G (P.E h c j)) x)) = false then (1 : ℝ) else 0)
    _ = ∏ _j : Fin P.m, (1 / 2 : ℝ) := Finset.prod_congr rfl (fun j _ => e2 _)
    _ = (1 / 2) ^ P.m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Equation (4.3), Lemma 5.1 and the union over atoms, in recursive form. -/
theorem miss_bound (hP : P.Ok)
    (hD : ∀ r : ℕ, P.r0 ≤ r → P.Dn r * (1 - P.p / 2) ^ (P.m * r) ≤ P.p) :
    ∀ (h c : ℕ), P.c0 ≤ c → c + P.τ h ≤ P.B → ∀ x : ℝ,
      ∑ ω, P.wO h ω * (if P.Miss h c ω x then (1 : ℝ) else 0)
        ≤ P.p + (1 - (1 / 2) ^ P.m) ^ h := by
  intro h
  induction h with
  | zero =>
    intro c _ _ x
    have h1 : ∀ ω : P.Om 0, P.wO 0 ω * (if P.Miss 0 c ω x then (1 : ℝ) else 0) = P.wO 0 ω :=
      fun ω => by rw [ite_cond_eq_true _ _ (eq_true (show P.Miss 0 c ω x from trivial)), mul_one]
    rw [Finset.sum_congr rfl (fun ω _ => h1 ω), P.sum_wO, pow_zero]
    linarith [hP.p0]
  | succ h ih =>
    intro c hc0 hc x
    set u : ℝ := 1 - (1 / 2) ^ P.m with hu
    have hu0 : 0 ≤ u := by
      have : ((1 : ℝ) / 2) ^ P.m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨T, hTc, hT12, hTrep⟩ := P.reps hP h c x
    have hind : ∀ (A : Prop) [Decidable A], (0 : ℝ) ≤ (if A then (1 : ℝ) else 0) := by
      intro A _; split_ifs <;> norm_num
    have hpt : ∀ ω : P.Om (h + 1), (if P.Miss (h + 1) c ω x then (1 : ℝ) else 0)
        ≤ ∑ t' ∈ T, (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0)
          + (if P.ch h c ω.1 x = Fin.last P.m then (0 : ℝ) else
              (if P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x
                then (1 : ℝ) else 0)) := by
      intro ω
      have hs0 : (0 : ℝ) ≤ ∑ t' ∈ T,
          (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => hind _)
      have hs1 : (0 : ℝ) ≤ (if P.ch h c ω.1 x = Fin.last P.m then (0 : ℝ) else
              (if P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x
                then (1 : ℝ) else 0)) := by
        split_ifs <;> norm_num
      by_cases hM : P.Miss (h + 1) c ω x
      · rw [if_pos hM]
        rcases (P.Miss_succ h c ω x).mp hM with ⟨hl, t, ht1, ht2, hA⟩ | ⟨hl, hM'⟩
        · obtain ⟨t', ht', hΦ⟩ := hTrep t ht1 ht2
          have hA' := P.allFail_congr hP h c ω x hΦ.symm hA
          have h1 : (1 : ℝ) ≤ ∑ t' ∈ T,
              (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0) := by
            calc (1 : ℝ) = (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t'
                  then (1 : ℝ) else 0) := (if_pos ⟨hl, hA'⟩).symm
              _ ≤ _ := Finset.single_le_sum
                  (f := fun t' => (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t'
                    then (1 : ℝ) else 0)) (fun _ _ => hind _) ht'
          linarith
        · rw [if_neg hl, if_pos hM']
          linarith
      · rw [if_neg hM]
        linarith
    -- the default part
    have hA : ∑ ω, P.wO (h + 1) ω * ∑ t' ∈ T,
        (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0)
        ≤ (1 / 2) ^ P.m * P.p := by
      have e1 : ∑ ω, P.wO (h + 1) ω * ∑ t' ∈ T,
          (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0)
          = ∑ t' ∈ T, ∑ ω, P.wO (h + 1) ω *
            (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun ω _ => Finset.mul_sum _ _ _)
      rw [e1, Finset.sum_congr rfl (fun t' ht' =>
        P.default_bound hP h c hc0 hc x (hT12 t' ht').1 (hT12 t' ht').2),
        Finset.sum_const, nsmul_eq_mul]
      have hD' := hD (P.r h) (P.r0_le_r h)
      have hpow : ((1 - P.p / 2) ^ P.r h) ^ P.m = (1 - P.p / 2) ^ (P.m * P.r h) := by
        rw [← pow_mul, mul_comm]
      rw [hpow]
      have hx0 : (0 : ℝ) ≤ (1 - P.p / 2) ^ (P.m * P.r h) :=
        pow_nonneg (by linarith [hP.p1]) _
      have hh : (0 : ℝ) ≤ (1 / 2) ^ P.m := by positivity
      calc (T.card : ℝ) * ((1 / 2) ^ P.m * (1 - P.p / 2) ^ (P.m * P.r h))
          = (1 / 2) ^ P.m * ((T.card : ℝ) * (1 - P.p / 2) ^ (P.m * P.r h)) := by ring
        _ ≤ (1 / 2) ^ P.m * (P.Dn (P.r h) * (1 - P.p / 2) ^ (P.m * P.r h)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTc hx0) hh
        _ ≤ (1 / 2) ^ P.m * P.p := mul_le_mul_of_nonneg_left hD' hh
    -- the non-default part
    have hB : ∑ ω, P.wO (h + 1) ω * (if P.ch h c ω.1 x = Fin.last P.m then (0 : ℝ) else
          (if P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x then (1 : ℝ) else 0))
        ≤ u * (P.p + u ^ h) := by
      rw [Ex_succ]
      have hμ0 : 0 ≤ P.p + u ^ h := add_nonneg hP.p0.le (pow_nonneg hu0 _)
      have hin : ∀ S : Fin P.m → P.Tab,
          ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
            (if P.ch h c S x = Fin.last P.m then (0 : ℝ) else
              (if P.Miss h (P.E h c (P.ch h c S x)) (sub (P.ch h c S x)) x then (1 : ℝ) else 0))
          ≤ (1 - (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0)) * (P.p + u ^ h) := by
        intro S
        by_cases hl : P.ch h c S x = Fin.last P.m
        · simp only [if_pos hl, mul_zero, Finset.sum_const_zero, sub_self, zero_mul, le_refl]
        · simp only [if_neg hl, sub_zero, one_mul]
          rw [pi_marginal (P.wO h) (P.sum_wO h) (P.ch h c S x)
            (fun ω => if P.Miss h (P.E h c (P.ch h c S x)) ω x then (1 : ℝ) else 0)]
          refine ih _ (le_trans hc0 (P.c_le_E h c _)) ?_ x
          have := P.E_le h c (Nat.lt_succ_iff.mp (P.ch h c S x).is_lt)
          omega
      calc ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
            ∑ sub : Fin (P.m + 1) → P.Om h, (∏ i, P.wO h (sub i)) *
              (if P.ch h c S x = Fin.last P.m then (0 : ℝ) else
                (if P.Miss h (P.E h c (P.ch h c S x)) (sub (P.ch h c S x)) x
                  then (1 : ℝ) else 0))
          ≤ ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
              ((1 - (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0)) * (P.p + u ^ h)) :=
            Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hin S)
              (Finset.prod_nonneg fun _ _ => wT_nonneg (by norm_num) (by norm_num) _))
        _ = (∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j))
              - ∑ S : Fin P.m → P.Tab, (∏ j, wT (1 / 2) (S j)) *
                (if P.ch h c S x = Fin.last P.m then (1 : ℝ) else 0)) * (P.p + u ^ h) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun S _ => by ring)
        _ = u * (P.p + u ^ h) := by rw [P.sum_wS, P.sum_wS_last h c x]
    calc ∑ ω, P.wO (h + 1) ω * (if P.Miss (h + 1) c ω x then (1 : ℝ) else 0)
        ≤ ∑ ω, P.wO (h + 1) ω *
            (∑ t' ∈ T, (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t'
                then (1 : ℝ) else 0)
              + (if P.ch h c ω.1 x = Fin.last P.m then (0 : ℝ) else
                (if P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x
                  then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (P.wO_nonneg hP _ ω))
      _ = ∑ ω, P.wO (h + 1) ω * ∑ t' ∈ T,
            (if P.ch h c ω.1 x = Fin.last P.m ∧ P.AllFail h c ω x t' then (1 : ℝ) else 0)
          + ∑ ω, P.wO (h + 1) ω * (if P.ch h c ω.1 x = Fin.last P.m then (0 : ℝ) else
              (if P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x
                then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun ω _ => mul_add _ _ _)
      _ ≤ (1 / 2) ^ P.m * P.p + u * (P.p + u ^ h) := add_le_add hA hB
      _ = P.p + u ^ (h + 1) := by rw [hu]; ring

end Par

end

end F084
