/-
Family 084, Sections 3-5: the deterministic side of the random construction.

A subtree of height `h` is described by one natural number `c`, the grid index of the edge entering
it (the leaf grid when `h = 0`).  Its root has `m + 1` children; child `j` is reached through an
edge whose window is `Ioc (L h c j) (E h c j)` and whose grid index is `E h c j`; the child subtree
has parameter `E h c j`.  Children `j < m` carry selector tables, child `m` is the default child.
Tables are recursive data: `Om 0` is a terminal table, `Om (h+1)` is the `m` selector tables of the
root together with the `m + 1` child subtrees.
-/
import F084.Grid
import F084.RandomProb

namespace F084

open Finset

noncomputable section

/-- Parameters of the construction. -/
structure Par where
  q : ℝ
  p : ℝ
  m : ℕ
  g : ℕ
  r0 : ℕ
  c0 : ℕ
  B : ℕ
  N1 : ℕ

namespace Par

variable (P : Par)

/-- Common resolution of all tables. -/
def N : ℕ := P.N1 + 1

/-- Grid size at index `b`. -/
abbrev G (b : ℕ) : ℕ := gridN P.q b

/-- Span (windows, gaps, and one trailing gap) of a subtree of height `h`. -/
def τ : ℕ → ℕ
  | 0 => 0
  | h + 1 => (P.m + 1) * (P.r0 + τ h + P.g + τ h)

/-- Window length of the edges leaving a vertex of height `h + 1`. -/
def r (h : ℕ) : ℕ := P.r0 + P.τ h

/-- Stride between consecutive sibling windows at height `h + 1`. -/
def β (h : ℕ) : ℕ := P.r h + P.g + P.τ h

/-- One less than the first index of the window of edge `j`. -/
def L (h c j : ℕ) : ℕ := c + P.g + j * P.β h

/-- Last index of the window of edge `j`; also its grid index and the parameter of its child. -/
def E (h c j : ℕ) : ℕ := P.L h c j + P.r h

/-- Standing hypotheses. -/
structure Ok : Prop where
  q0 : 0 < P.q
  q1 : P.q < 1
  p0 : 0 < P.p
  p1 : P.p < 1
  hc0 : 2 * P.q ^ P.c0 ≤ 1 / 4
  hN : P.N = gridN P.q P.B

theorem τ_succ (h : ℕ) : P.τ (h + 1) = (P.m + 1) * P.β h := rfl

theorem τ_le_r (h : ℕ) : P.τ h ≤ P.r h := Nat.le_add_left _ _

theorem r0_le_r (h : ℕ) : P.r0 ≤ P.r h := Nat.le_add_right _ _

theorem c_le_E (h c j : ℕ) : c ≤ P.E h c j := by
  unfold E L; omega

theorem c_le_L (h c j : ℕ) : c + P.g ≤ P.L h c j := by
  unfold L; omega

theorem E_le (h c : ℕ) {j : ℕ} (hj : j ≤ P.m) : P.E h c j + P.τ h ≤ c + P.τ (h + 1) := by
  have h1 : (j + 1) * P.β h ≤ (P.m + 1) * P.β h := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at h1
  have hβ : P.β h = P.r h + P.g + P.τ h := rfl
  rw [P.τ_succ]
  unfold E L
  omega

theorem E_add_g_le_L (h c : ℕ) {j' j : ℕ} (hj : j' < j) : P.E h c j' + P.g ≤ P.L h c j := by
  have h1 : (j' + 1) * P.β h ≤ j * P.β h := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h1
  have hβ : P.β h = P.r h + P.g + P.τ h := rfl
  unfold E L
  omega

theorem E_mono (h c : ℕ) {j' j : ℕ} (hj : j' ≤ j) : P.E h c j' ≤ P.E h c j := by
  have h1 : j' * P.β h ≤ j * P.β h := Nat.mul_le_mul_right _ hj
  unfold E L
  omega

/-! ### Window starts and the index set -/

/-- The numbers `L` (window start minus one) of all windows of the subtree `(h, c)`. -/
def LS : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | h + 1, c => (Finset.range (P.m + 1)).biUnion
      (fun j => insert (P.L h c j) (LS h (P.E h c j)))

/-- All window indices of the subtree `(h, c)`. -/
def Idx : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | h + 1, c => (Finset.range (P.m + 1)).biUnion
      (fun j => Finset.Ioc (P.L h c j) (P.E h c j) ∪ Idx h (P.E h c j))

/-- Bound for the number of windows. -/
def Kc (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => (m + 1) * (Kc m h + 1)

theorem LS_succ (h c : ℕ) : P.LS (h + 1) c = (Finset.range (P.m + 1)).biUnion
    (fun j => insert (P.L h c j) (P.LS h (P.E h c j))) := rfl

theorem Idx_succ (h c : ℕ) : P.Idx (h + 1) c = (Finset.range (P.m + 1)).biUnion
    (fun j => Finset.Ioc (P.L h c j) (P.E h c j) ∪ P.Idx h (P.E h c j)) := rfl

theorem L_mem_LS (h c : ℕ) {j : ℕ} (hj : j < P.m + 1) : P.L h c j ∈ P.LS (h + 1) c := by
  rw [LS_succ, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_insert_self _ _⟩

theorem LS_sub (h c : ℕ) {j : ℕ} (hj : j < P.m + 1) {l : ℕ} (hl : l ∈ P.LS h (P.E h c j)) :
    l ∈ P.LS (h + 1) c := by
  rw [LS_succ, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_insert_of_mem hl⟩

theorem Ioc_sub_Idx (h c : ℕ) {j : ℕ} (hj : j < P.m + 1) {n : ℕ}
    (hn : n ∈ Finset.Ioc (P.L h c j) (P.E h c j)) : n ∈ P.Idx (h + 1) c := by
  rw [Idx_succ, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_union_left _ hn⟩

theorem Idx_sub (h c : ℕ) {j : ℕ} (hj : j < P.m + 1) {n : ℕ} (hn : n ∈ P.Idx h (P.E h c j)) :
    n ∈ P.Idx (h + 1) c := by
  rw [Idx_succ, Finset.mem_biUnion]
  exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_union_right _ hn⟩

theorem LS_card : ∀ h c, (P.LS h c).card ≤ Kc P.m h
  | 0, c => by simp [LS, Kc]
  | h + 1, c => by
    rw [LS_succ]
    calc _ ≤ ∑ j ∈ Finset.range (P.m + 1), (insert (P.L h c j) (P.LS h (P.E h c j))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (P.m + 1), (Kc P.m h + 1) :=
          Finset.sum_le_sum (fun j _ =>
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (LS_card h _)))
      _ = Kc P.m (h + 1) := by simp [Kc]

theorem LS_ge : ∀ h c l, l ∈ P.LS h c → c + P.g ≤ l
  | 0, c, l, hl => by simp [LS] at hl
  | h + 1, c, l, hl => by
    rw [LS_succ, Finset.mem_biUnion] at hl
    obtain ⟨j, _, hj⟩ := hl
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact P.c_le_L h c j
    · have := LS_ge h _ l hj
      have := P.c_le_E h c j
      omega

theorem idx_gt : ∀ h c n, n ∈ P.Idx h c → ∃ l ∈ P.LS h c, l < n
  | 0, c, n, hn => by simp [Idx] at hn
  | h + 1, c, n, hn => by
    rw [Idx_succ, Finset.mem_biUnion] at hn
    obtain ⟨j, hjr, hj⟩ := hn
    have hjlt := Finset.mem_range.mp hjr
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ⟨_, P.L_mem_LS h c hjlt, (Finset.mem_Ioc.mp hj).1⟩
    · obtain ⟨l, hl, hln⟩ := idx_gt h _ n hj
      exact ⟨l, P.LS_sub h c hjlt hl, hln⟩

/-! ### Tables, routing, membership -/

/-- A table at the common resolution. -/
abbrev Tab : Type := Fin P.N → Bool

/-- Address of a key in a table. -/
def fk (k : ℕ) : Fin P.N := ⟨k % P.N, Nat.mod_lt _ (Nat.succ_pos P.N1)⟩

/-- All tables of a subtree of height `h`. -/
def Om : ℕ → Type
  | 0 => P.Tab
  | h + 1 => (Fin P.m → P.Tab) × (Fin (P.m + 1) → Om h)

instance instFintypeOm : ∀ h, Fintype (P.Om h)
  | 0 => inferInstanceAs (Fintype P.Tab)
  | h + 1 => by
    haveI := instFintypeOm h
    exact inferInstanceAs (Fintype ((Fin P.m → P.Tab) × (Fin (P.m + 1) → P.Om h)))

/-- Selector values of a point at the root of the subtree `(h + 1, c)`. -/
def sel (h c : ℕ) (S : Fin P.m → P.Tab) (z : ℝ) : Fin P.m → Bool :=
  fun j => S j (P.fk (key (P.G (P.E h c j)) z))

/-- The child chosen by a point at the root of the subtree `(h + 1, c)`. -/
def ch (h c : ℕ) (S : Fin P.m → P.Tab) (z : ℝ) : Fin (P.m + 1) := firstTrue (P.sel h c S z)

/-- Membership of a point in the random set of the subtree `(h, c)`. -/
def mem : (h : ℕ) → ℕ → P.Om h → ℝ → Bool
  | 0, c, T, z => (show P.Tab from T) (P.fk (key (P.G c) z))
  | h + 1, c, ω, z =>
      mem h (P.E h c (P.ch h c ω.1 z)) (ω.2 (P.ch h c ω.1 z)) z

theorem mem_zero (c : ℕ) (T : P.Om 0) (z : ℝ) :
    P.mem 0 c T z = (show P.Tab from T) (P.fk (key (P.G c) z)) := rfl

theorem mem_succ (h c : ℕ) (ω : P.Om (h + 1)) (z : ℝ) :
    P.mem (h + 1) c ω z = P.mem h (P.E h c (P.ch h c ω.1 z)) (ω.2 (P.ch h c ω.1 z)) z := rfl

/-- Membership in the subtree `(h, c)` is decided by the key at any grid index `≥ c + τ h`. -/
theorem mem_congr (hP : P.Ok) : ∀ (h c : ℕ) (ω : P.Om h) (b : ℕ) (z z' : ℝ),
    c + P.τ h ≤ b → key (P.G b) z = key (P.G b) z' → P.mem h c ω z = P.mem h c ω z' := by
  intro h
  induction h with
  | zero =>
    intro c ω b z z' hb hk
    rw [mem_zero, mem_zero,
      key_eq_of_fine (gridN_mono hP.q0 hP.q1 (by omega : c ≤ b)) (gridN_pos _ _) hk]
  | succ h ih =>
    intro c ω b z z' hb hk
    have hsel : P.sel h c ω.1 z = P.sel h c ω.1 z' := by
      funext j
      have hj : P.E h c j ≤ b := by
        have := P.E_le h c (Nat.le_of_lt j.is_lt)
        omega
      show ω.1 j (P.fk (key (P.G (P.E h c j)) z)) = ω.1 j (P.fk (key (P.G (P.E h c j)) z'))
      rw [key_eq_of_fine (gridN_mono hP.q0 hP.q1 hj) (gridN_pos _ _) hk]
    have hch : P.ch h c ω.1 z = P.ch h c ω.1 z' := by
      unfold ch; rw [hsel]
    rw [mem_succ, mem_succ, hch]
    refine ih _ _ b z z' ?_ hk
    have := P.E_le h c (Nat.lt_succ_iff.mp (P.ch h c ω.1 z').is_lt)
    omega

/-! ### Stability -/

/-- Stability of the centre `x` at the window starting at `l + 1`. -/
def StabAt (x : ℝ) (l : ℕ) : Prop := x ∉ unstable (P.G (l - P.g)) (2 * P.q ^ (l + 1))

theorem stab_key (hP : P.Ok) {x : ℝ} {l n : ℕ} {t : ℝ} {b : ℕ} (hs : P.StabAt x l) (hn : l < n)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (hb : b + P.g ≤ l) :
    key (P.G b) (x + t * P.q ^ n) = key (P.G b) x := by
  have hqn : 0 < P.q ^ n := pow_pos hP.q0 n
  have hqle : P.q ^ n ≤ P.q ^ (l + 1) := qpow_anti hP.q0 hP.q1 hn
  have hδ : 0 ≤ t * P.q ^ n := by positivity
  have hδle : t * P.q ^ n ≤ 2 * P.q ^ (l + 1) := by nlinarith
  have hns : x ∉ unstable (P.G (l - P.g)) (t * P.q ^ n) := by
    rintro ⟨k, h1, h2⟩
    exact hs ⟨k, h1, h2.trans (by linarith)⟩
  have h := key_eq_of_not_mem_unstable (gridN_pos _ _) hδ hns
  exact key_eq_of_fine (gridN_mono hP.q0 hP.q1 (by omega : b ≤ l - P.g)) (gridN_pos _ _) h

/-! ### The miss event and its deterministic reduction -/

/-- All local tests at the root of `(h + 1, c)` fail at scale `t`. -/
def AllFail (h c : ℕ) (ω : P.Om (h + 1)) (x t : ℝ) : Prop :=
  ∀ j : Fin P.m, ∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
    ¬ (P.sel h c ω.1 (x + t * P.q ^ n) j = true ∧
       P.mem h (P.E h c j) (ω.2 j.castSucc) (x + t * P.q ^ n) = true)

/-- Either the route of `x` never takes a default child, or at its first default vertex some
scale `t ∈ [1,2]` fails every local test. -/
def Miss : (h : ℕ) → ℕ → P.Om h → ℝ → Prop
  | 0, _, _, _ => True
  | h + 1, c, ω, x =>
      (P.ch h c ω.1 x = Fin.last P.m ∧ ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ P.AllFail h c ω x t) ∨
      (P.ch h c ω.1 x ≠ Fin.last P.m ∧
        Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x)

theorem Miss_succ (h c : ℕ) (ω : P.Om (h + 1)) (x : ℝ) :
    P.Miss (h + 1) c ω x ↔
      (P.ch h c ω.1 x = Fin.last P.m ∧ ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ P.AllFail h c ω x t) ∨
      (P.ch h c ω.1 x ≠ Fin.last P.m ∧
        P.Miss h (P.E h c (P.ch h c ω.1 x)) (ω.2 (P.ch h c ω.1 x)) x) := Iff.rfl

/-- Lemma 4.2 (preservation of routing), in recursive form: at a stable centre, a scale that
misses the random set at every window index forces the miss event. -/
theorem miss_of_bad (hP : P.Ok) : ∀ (h c : ℕ) (ω : P.Om h) (x : ℝ),
    (∀ l ∈ P.LS h c, P.StabAt x l) →
    (∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ ∀ n ∈ P.Idx h c, P.mem h c ω (x + t * P.q ^ n) = false) →
    P.Miss h c ω x := by
  intro h
  induction h with
  | zero => intro c ω x _ _; trivial
  | succ h ih =>
    rintro c ω x hst ⟨t, ht1, ht2, hbad⟩
    rw [Miss_succ]
    by_cases hl : P.ch h c ω.1 x = Fin.last P.m
    · left
      refine ⟨hl, t, ht1, ht2, ?_⟩
      rintro j n hn ⟨hsel, hmem⟩
      have hx0 : ∀ j', P.sel h c ω.1 x j' = false := firstTrue_eq_last.mp hl
      have hjlt : (j : ℕ) < P.m + 1 := Nat.lt_succ_of_lt j.is_lt
      have hstj := hst _ (P.L_mem_LS h c hjlt)
      have hn1 := (Finset.mem_Ioc.mp hn).1
      have hch : P.ch h c ω.1 (x + t * P.q ^ n) = j.castSucc := by
        refine firstTrue_eq_castSucc.mpr ⟨hsel, fun j' hj' => ?_⟩
        show ω.1 j' (P.fk (key (P.G (P.E h c j')) (x + t * P.q ^ n))) = false
        rw [P.stab_key hP hstj hn1 ht1 ht2 (P.E_add_g_le_L h c (Fin.lt_def.mp hj'))]
        exact hx0 j'
      have h3 := hbad n (P.Ioc_sub_Idx h c hjlt hn)
      rw [mem_succ, hch] at h3
      have h4 : P.mem h (P.E h c j) (ω.2 j.castSucc) (x + t * P.q ^ n) = false := h3
      rw [h4] at hmem
      cases hmem
    · right
      refine ⟨hl, ?_⟩
      obtain ⟨j0, hj0⟩ := Fin.exists_castSucc_eq.mpr hl
      have hspec := firstTrue_eq_castSucc.mp hj0.symm
      have hj0lt : (j0 : ℕ) < P.m + 1 := Nat.lt_succ_of_lt j0.is_lt
      have key1 : ∀ n ∈ P.Idx h (P.E h c j0),
          P.mem h (P.E h c j0) (ω.2 j0.castSucc) (x + t * P.q ^ n) = false := by
        intro n hn
        obtain ⟨l, hl', hln⟩ := P.idx_gt h _ n hn
        have hge := P.LS_ge h _ l hl'
        have hstL := hst l (P.LS_sub h c hj0lt hl')
        have hch : P.ch h c ω.1 (x + t * P.q ^ n) = j0.castSucc := by
          refine firstTrue_eq_castSucc.mpr ⟨?_, fun j' hj' => ?_⟩
          · show ω.1 j0 (P.fk (key (P.G (P.E h c j0)) (x + t * P.q ^ n))) = true
            rw [P.stab_key hP hstL hln ht1 ht2 hge]
            exact hspec.1
          · show ω.1 j' (P.fk (key (P.G (P.E h c j')) (x + t * P.q ^ n))) = false
            rw [P.stab_key hP hstL hln ht1 ht2
              (le_trans (Nat.add_le_add_right
                (P.E_mono h c (le_of_lt (Fin.lt_def.mp hj'))) _) hge)]
            exact hspec.2 j' hj'
        have h3 := hbad n (P.Idx_sub h c hj0lt hn)
        rw [mem_succ, hch] at h3
        exact h3
      have h5 := ih (P.E h c j0) (ω.2 j0.castSucc) x
        (fun l hl' => hst l (P.LS_sub h c hj0lt hl')) ⟨t, ht1, ht2, key1⟩
      rw [← hj0]
      exact h5

/-! ### Finitely many representative scales -/

/-- Sum of the integer cell numbers, at the finest grid of each block, of all test points. -/
def Phi (h c : ℕ) (x t : ℝ) : ℤ :=
  ∑ j ∈ Finset.range P.m, ∑ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
    ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t * P.q ^ n)⌋

theorem Phi_term_mono (hP : P.Ok) (b n : ℕ) (x : ℝ) {t t' : ℝ} (htt : t ≤ t') :
    ⌊(P.G b : ℝ) * (x + t * P.q ^ n)⌋ ≤ ⌊(P.G b : ℝ) * (x + t' * P.q ^ n)⌋ := by
  have hq := pow_nonneg hP.q0.le n
  have hG : (0 : ℝ) ≤ P.G b := Nat.cast_nonneg _
  exact Int.floor_le_floor (mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_right htt hq]) hG)

theorem Phi_mono (hP : P.Ok) (h c : ℕ) (x : ℝ) {t t' : ℝ} (htt : t ≤ t') :
    P.Phi h c x t ≤ P.Phi h c x t' :=
  Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => P.Phi_term_mono hP _ _ x htt))

theorem Phi_floor_eq (hP : P.Ok) {h c : ℕ} {x t t' : ℝ} (hΦ : P.Phi h c x t = P.Phi h c x t') :
    ∀ j ∈ Finset.range P.m, ∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
      ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t * P.q ^ n)⌋
        = ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t' * P.q ^ n)⌋ := by
  wlog htt : t ≤ t' generalizing t t'
  · intro j hj n hn
    exact (this hΦ.symm (le_of_lt (not_le.mp htt)) j hj n hn).symm
  have hmono : ∀ j ∈ Finset.range P.m, ∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
      0 ≤ ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t' * P.q ^ n)⌋
        - ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t * P.q ^ n)⌋ :=
    fun j _ n _ => sub_nonneg.mpr (P.Phi_term_mono hP _ _ x htt)
  have hsum : ∑ j ∈ Finset.range P.m, ∑ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
      (⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t' * P.q ^ n)⌋
        - ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t * P.q ^ n)⌋) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact hΦ.symm
  intro j hj n hn
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => Finset.sum_nonneg (hmono j hj))).mp hsum j hj
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (hmono j hj)).mp h1 n hn
  omega

/-- The local tests at two scales with the same `Phi` agree. -/
theorem allFail_congr (hP : P.Ok) (h c : ℕ) (ω : P.Om (h + 1)) (x : ℝ) {t t' : ℝ}
    (hΦ : P.Phi h c x t = P.Phi h c x t') (hA : P.AllFail h c ω x t) : P.AllFail h c ω x t' := by
  intro j n hn
  have hfl := P.Phi_floor_eq hP hΦ j (Finset.mem_range.mpr j.is_lt) n hn
  have hk : key (P.G (P.E h c j + P.τ h)) (x + t * P.q ^ n)
      = key (P.G (P.E h c j + P.τ h)) (x + t' * P.q ^ n) :=
    key_eq_of_int_cell (gridN_pos _ _) ⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + t * P.q ^ n)⌋
      (Int.floor_le _) (Int.lt_floor_add_one _)
      (by rw [hfl]; exact Int.floor_le _) (by rw [hfl]; exact Int.lt_floor_add_one _)
  have hs : P.sel h c ω.1 (x + t' * P.q ^ n) j = P.sel h c ω.1 (x + t * P.q ^ n) j := by
    show ω.1 j (P.fk (key (P.G (P.E h c j)) (x + t' * P.q ^ n)))
      = ω.1 j (P.fk (key (P.G (P.E h c j)) (x + t * P.q ^ n)))
    rw [key_eq_of_fine (gridN_mono hP.q0 hP.q1 (Nat.le_add_right _ _)) (gridN_pos _ _) hk]
  have hm : P.mem h (P.E h c j) (ω.2 j.castSucc) (x + t' * P.q ^ n)
      = P.mem h (P.E h c j) (ω.2 j.castSucc) (x + t * P.q ^ n) :=
    (P.mem_congr hP h _ _ _ _ _ le_rfl hk).symm
  rw [hs, hm]
  exact hA j n hn

/-- Bound for the number of representative scales. -/
def Dn (r : ℕ) : ℝ := 1 + P.m * r * (1 + 2 * cq P.q * (P.q⁻¹) ^ (2 * r))

theorem grid_pow (hP : P.Ok) {n b k : ℕ} (hnb : n ≤ b) (hbk : b ≤ n + k) :
    (P.G b : ℝ) * P.q ^ n ≤ 2 * cq P.q * (P.q⁻¹) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnb
  have hq0 := hP.q0
  have h1 : (P.G (n + d) : ℝ) < 2 * cq P.q * (P.q⁻¹) ^ (n + d) := gridN_upper hP.q0 hP.q1 _
  have h2 : (P.q⁻¹) ^ n * P.q ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
  have hinv : 1 ≤ P.q⁻¹ := (one_le_inv₀ hq0).mpr hP.q1.le
  have h3 : (P.q⁻¹) ^ d ≤ (P.q⁻¹) ^ k := pow_le_pow_right₀ hinv (by omega)
  have hc : 0 ≤ cq P.q := by linarith [cq_ge_four hP.q0 hP.q1]
  have hqn : 0 < P.q ^ n := pow_pos hq0 n
  calc (P.G (n + d) : ℝ) * P.q ^ n ≤ 2 * cq P.q * (P.q⁻¹) ^ (n + d) * P.q ^ n :=
        mul_le_mul_of_nonneg_right h1.le hqn.le
    _ = 2 * cq P.q * (P.q⁻¹) ^ d * ((P.q⁻¹) ^ n * P.q ^ n) := by rw [pow_add]; ring
    _ = 2 * cq P.q * (P.q⁻¹) ^ d := by rw [h2, mul_one]
    _ ≤ 2 * cq P.q * (P.q⁻¹) ^ k := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Lemma 5.1, the counting part: finitely many scales represent all of `[1,2]`. -/
theorem reps (hP : P.Ok) (h c : ℕ) (x : ℝ) :
    ∃ T : Finset ℝ, (T.card : ℝ) ≤ P.Dn (P.r h) ∧ (∀ t' ∈ T, 1 ≤ t' ∧ t' ≤ 2) ∧
      ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ∃ t' ∈ T, P.Phi h c x t' = P.Phi h c x t := by
  classical
  let rep : ℤ → ℝ := fun v =>
    if hv : ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧ P.Phi h c x t = v then Classical.choose hv else 1
  have hrep : ∀ v, 1 ≤ rep v ∧ rep v ≤ 2 := by
    intro v
    simp only [rep]
    split_ifs with hv
    · exact ⟨(Classical.choose_spec hv).1, (Classical.choose_spec hv).2.1⟩
    · norm_num
  have hrep2 : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → P.Phi h c x (rep (P.Phi h c x t)) = P.Phi h c x t := by
    intro t h1 h2
    have hv : ∃ t' : ℝ, 1 ≤ t' ∧ t' ≤ 2 ∧ P.Phi h c x t' = P.Phi h c x t := ⟨t, h1, h2, rfl⟩
    simp only [rep, hv, ↓reduceDIte]
    exact (Classical.choose_spec hv).2.2
  refine ⟨(Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)).image rep, ?_, ?_, ?_⟩
  · have h12 := P.Phi_mono hP h c x (by norm_num : (1 : ℝ) ≤ 2)
    have hc1 : (((Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)).image rep).card : ℝ)
        ≤ ((P.Phi h c x 2 - P.Phi h c x 1 : ℤ) : ℝ) + 1 := by
      have h0 := Finset.card_image_le (s := Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)) (f := rep)
      rw [Int.card_Icc] at h0
      have h3 : (((P.Phi h c x 2 + 1 - P.Phi h c x 1).toNat : ℕ) : ℤ)
          = P.Phi h c x 2 + 1 - P.Phi h c x 1 := Int.toNat_of_nonneg (by omega)
      have h4 : ((((Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)).image rep).card : ℕ) : ℤ)
          ≤ P.Phi h c x 2 - P.Phi h c x 1 + 1 := by
        have : ((((Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)).image rep).card : ℕ) : ℤ)
            ≤ (((P.Phi h c x 2 + 1 - P.Phi h c x 1).toNat : ℕ) : ℤ) := by exact_mod_cast h0
        omega
      have h5 : ((((((Finset.Icc (P.Phi h c x 1) (P.Phi h c x 2)).image rep).card : ℕ) : ℤ)) : ℝ)
          ≤ ((P.Phi h c x 2 - P.Phi h c x 1 + 1 : ℤ) : ℝ) := Int.cast_le.mpr h4
      push_cast at h5 ⊢
      linarith
    have hterm : ∀ j ∈ Finset.range P.m, ∀ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
        ((⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + 2 * P.q ^ n)⌋ : ℤ) : ℝ)
          - ((⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + 1 * P.q ^ n)⌋ : ℤ) : ℝ)
          ≤ 1 + 2 * cq P.q * (P.q⁻¹) ^ (2 * P.r h) := by
      intro j _ n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      have a1 := Int.floor_le ((P.G (P.E h c j + P.τ h) : ℝ) * (x + 2 * P.q ^ n))
      have a2 := Int.lt_floor_add_one ((P.G (P.E h c j + P.τ h) : ℝ) * (x + 1 * P.q ^ n))
      have hτ := P.τ_le_r h
      have a3 := P.grid_pow hP (n := n) (b := P.E h c j + P.τ h) (k := 2 * P.r h)
        (by omega) (by unfold E at hn2 ⊢; omega)
      nlinarith
    have hc2 : ((P.Phi h c x 2 - P.Phi h c x 1 : ℤ) : ℝ)
        ≤ P.m * P.r h * (1 + 2 * cq P.q * (P.q⁻¹) ^ (2 * P.r h)) := by
      have e : ((P.Phi h c x 2 - P.Phi h c x 1 : ℤ) : ℝ)
          = ∑ j ∈ Finset.range P.m, ∑ n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            (((⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + 2 * P.q ^ n)⌋ : ℤ) : ℝ)
              - ((⌊(P.G (P.E h c j + P.τ h) : ℝ) * (x + 1 * P.q ^ n)⌋ : ℤ) : ℝ)) := by
        unfold Phi
        push_cast
        simp only [Finset.sum_sub_distrib]
      rw [e]
      calc _ ≤ ∑ j ∈ Finset.range P.m, ∑ _n ∈ Finset.Ioc (P.L h c j) (P.E h c j),
            (1 + 2 * cq P.q * (P.q⁻¹) ^ (2 * P.r h)) :=
            Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (hterm j hj))
        _ = P.m * P.r h * (1 + 2 * cq P.q * (P.q⁻¹) ^ (2 * P.r h)) := by
            simp only [Finset.sum_const, Nat.card_Ioc, Finset.card_range, E, Nat.add_sub_cancel_left,
              nsmul_eq_mul]
            ring
    unfold Dn
    linarith
  · intro t' ht'
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hrep v
  · intro t h1 h2
    refine ⟨rep (P.Phi h c x t), Finset.mem_image.mpr ⟨_, ?_, rfl⟩, hrep2 t h1 h2⟩
    exact Finset.mem_Icc.mpr ⟨P.Phi_mono hP h c x h1, P.Phi_mono hP h c x h2⟩

end Par

end

end F084
