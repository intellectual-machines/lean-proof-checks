import Mathlib

/-!
Trigonometric polynomials as functions of `θ`.

`tb` is the basis `cos^k θ (k ≤ 7)`, `sin θ cos^k θ (k ≤ 6)` of the 15-dimensional space
`𝒯₇` of real trigonometric polynomials of degree at most seven, `tcoord` are dual coordinate
functionals (extended to all functions), and `T n` is the span of the monomials
`cos^i θ sin^j θ` with `i + j ≤ n`.
-/

namespace F095

noncomputable section

open Real

/-- Index type of the basis of `𝒯₇` (15 elements). -/
abbrev TIdx := Fin 8 ⊕ Fin 7

/-- The basis `cos^k`, `sin · cos^k` of `𝒯₇`. -/
def tb : TIdx → (ℝ → ℝ)
  | Sum.inl k => fun θ => cos θ ^ (k : ℕ)
  | Sum.inr k => fun θ => sin θ * cos θ ^ (k : ℕ)

/-- Coefficients to functions. -/
def tbMap : (TIdx → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun g := fun θ => ∑ k, g k * tb k θ
  map_add' g g' := by
    funext θ
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a g := by
    funext θ
    show ∑ k, (a * g k) * tb k θ = a * ∑ k, g k * tb k θ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem tbMap_apply (g : TIdx → ℝ) (θ : ℝ) : tbMap g θ = ∑ k, g k * tb k θ := rfl

theorem tbMap_single (l : TIdx) : tbMap (Pi.single l 1) = tb l := by
  funext θ
  rw [tbMap_apply, Finset.sum_eq_single l]
  · simp
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

/-- The basis functions are linearly independent. -/
theorem tbMap_ker : LinearMap.ker tbMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro g hg
  have H : ∀ θ : ℝ, (∑ k : Fin 8, g (Sum.inl k) * cos θ ^ (k : ℕ)) +
      sin θ * ∑ k : Fin 7, g (Sum.inr k) * cos θ ^ (k : ℕ) = 0 := by
    intro θ
    have h := congrFun hg θ
    rw [tbMap_apply, Fintype.sum_sum_type] at h
    rw [Finset.mul_sum]
    have e : ∀ k : Fin 7, sin θ * (g (Sum.inr k) * cos θ ^ (k : ℕ)) =
        g (Sum.inr k) * tb (Sum.inr k) θ := fun k => by simp only [tb]; ring
    simp only [e]
    exact h
  have hP : ∀ x : ℝ, (∑ k : Fin 8, Polynomial.C (g (Sum.inl k)) * Polynomial.X ^ (k : ℕ)).eval x =
      ∑ k : Fin 8, g (Sum.inl k) * x ^ (k : ℕ) := by
    intro x
    simp [Polynomial.eval_finsetSum]
  have hQ : ∀ x : ℝ, (∑ k : Fin 7, Polynomial.C (g (Sum.inr k)) * Polynomial.X ^ (k : ℕ)).eval x =
      ∑ k : Fin 7, g (Sum.inr k) * x ^ (k : ℕ) := by
    intro x
    simp [Polynomial.eval_finsetSum]
  have key : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      (∑ k : Fin 8, g (Sum.inl k) * x ^ (k : ℕ)) = 0 ∧
      sin (arccos x) * (∑ k : Fin 7, g (Sum.inr k) * x ^ (k : ℕ)) = 0 := by
    intro x hx1 hx2
    have h1 := H (arccos x)
    have h2 := H (-arccos x)
    rw [cos_neg, sin_neg] at h2
    rw [cos_arccos hx1 hx2] at h1 h2
    constructor <;> linarith
  have hP0 : (∑ k : Fin 8, Polynomial.C (g (Sum.inl k)) * Polynomial.X ^ (k : ℕ)) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num))
    intro x hx
    show Polynomial.IsRoot _ x
    rw [Polynomial.IsRoot, hP]
    exact (key x hx.1 hx.2).1
  have hQ0 : (∑ k : Fin 7, Polynomial.C (g (Sum.inr k)) * Polynomial.X ^ (k : ℕ)) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num))
    intro x hx
    show Polynomial.IsRoot _ x
    rw [Polynomial.IsRoot, hQ]
    have hs : 0 < sin (arccos x) := by
      rw [sin_arccos]
      exact Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
    rcases mul_eq_zero.mp (key x hx.1.le hx.2.le).2 with h | h
    · exact absurd h hs.ne'
    · exact h
  funext i
  rcases i with k | k
  · have hc : (∑ k : Fin 8, Polynomial.C (g (Sum.inl k)) * Polynomial.X ^ (k : ℕ)).coeff (k : ℕ) =
        g (Sum.inl k) := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hb (Fin.ext h).symm
      · simp
    rw [hP0] at hc
    simpa using hc.symm
  · have hc : (∑ k : Fin 7, Polynomial.C (g (Sum.inr k)) * Polynomial.X ^ (k : ℕ)).coeff (k : ℕ) =
        g (Sum.inr k) := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hb (Fin.ext h).symm
      · simp
    rw [hQ0] at hc
    simpa using hc.symm

/-- A left inverse of `tbMap`. -/
def tInv : (ℝ → ℝ) →ₗ[ℝ] (TIdx → ℝ) :=
  (tbMap.exists_leftInverse_of_injective tbMap_ker).choose

theorem tInv_comp : tInv ∘ₗ tbMap = LinearMap.id :=
  (tbMap.exists_leftInverse_of_injective tbMap_ker).choose_spec

/-- Coordinate functionals dual to `tb`, extended to all functions. -/
def tcoord (k : TIdx) : (ℝ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k ∘ₗ tInv

theorem tcoord_tb (k l : TIdx) : tcoord k (tb l) = if k = l then 1 else 0 := by
  have h := LinearMap.congr_fun tInv_comp (Pi.single l (1 : ℝ))
  rw [LinearMap.comp_apply, LinearMap.id_apply, tbMap_single] at h
  simp only [tcoord, LinearMap.comp_apply, LinearMap.proj_apply, h, Pi.single_apply]

theorem sum_tcoord (f : ℝ → ℝ) (hf : f ∈ Submodule.span ℝ (Set.range tb)) (θ : ℝ) :
    ∑ k, tb k θ * tcoord k f = f θ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [Finset.sum_eq_single l]
    · rw [tcoord_tb, if_pos rfl, mul_one]
    · intro k _ hk
      rw [tcoord_tb, if_neg hk, mul_zero]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, Pi.add_apply]
  | smul a x _ hx =>
    have e : ∀ k, tb k θ * tcoord k (a • x) = a * (tb k θ * tcoord k x) := fun k => by
      rw [map_smul, smul_eq_mul]; ring
    simp only [e, ← Finset.mul_sum, hx, Pi.smul_apply, smul_eq_mul]

/-- The monomial `cos^i θ sin^j θ`. -/
def mono (i j : ℕ) : ℝ → ℝ := fun θ => cos θ ^ i * sin θ ^ j

/-- Trigonometric polynomials of degree at most `n`. -/
def T (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ i j, i + j ≤ n ∧ f = mono i j}

theorem mono_mem {i j n : ℕ} (h : i + j ≤ n) : mono i j ∈ T n :=
  Submodule.subset_span ⟨i, j, h, rfl⟩

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Submodule.span_mono fun _ ⟨i, j, hij, hf⟩ => ⟨i, j, hij.trans h, hf⟩

theorem T_mul_le (a b : ℕ) : T a * T b ≤ T (a + b) := by
  rw [T, T, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨f, ⟨i, j, hij, rfl⟩, g, ⟨i', j', hij', rfl⟩, rfl⟩
  have e : mono i j * mono i' j' = mono (i + i') (j + j') := by
    funext θ
    simp only [mono, Pi.mul_apply, pow_add]
    ring
  show mono i j * mono i' j' ∈ T (a + b)
  rw [e]
  exact mono_mem (by omega)

theorem T_mul_mem {a b : ℕ} {f g : ℝ → ℝ} (hf : f ∈ T a) (hg : g ∈ T b) : f * g ∈ T (a + b) :=
  T_mul_le a b (Submodule.mul_mem_mul hf hg)

theorem const_mem (r : ℝ) (n : ℕ) : (fun _ : ℝ => r) ∈ T n := by
  have e : (fun _ : ℝ => r) = r • mono 0 0 := by
    funext θ
    simp [mono]
  rw [e]
  exact Submodule.smul_mem _ _ (mono_mem (Nat.zero_le _))

theorem mono_mem_span (j : ℕ) : ∀ i, i + j ≤ 7 → mono i j ∈ Submodule.span ℝ (Set.range tb) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hij
    match j, ih, hij with
    | 0, _, hij =>
      have e : mono i 0 = tb (Sum.inl ⟨i, by omega⟩) := by
        funext θ
        simp [mono, tb]
      rw [e]
      exact Submodule.subset_span ⟨_, rfl⟩
    | 1, _, hij =>
      have e : mono i 1 = tb (Sum.inr ⟨i, by omega⟩) := by
        funext θ
        simp [mono, tb, mul_comm]
      rw [e]
      exact Submodule.subset_span ⟨_, rfl⟩
    | j + 2, ih, hij =>
      have e : mono i (j + 2) = mono i j - mono (i + 2) j := by
        funext θ
        simp only [mono, Pi.sub_apply]
        rw [pow_add (sin θ) j 2, sin_sq, pow_add (cos θ) i 2]
        ring
      rw [e]
      exact Submodule.sub_mem _ (ih j (by omega) i (by omega)) (ih j (by omega) (i + 2) (by omega))

theorem T7_le : T 7 ≤ Submodule.span ℝ (Set.range tb) :=
  Submodule.span_le.mpr (by
    rintro _ ⟨i, j, hij, rfl⟩
    exact mono_mem_span j i hij)

/-- The basis `1, cos θ, sin θ, cos 2θ, sin 2θ` of the test space `𝒯₂`. -/
def tf : Fin 5 → (ℝ → ℝ) :=
  ![fun _ => 1, fun θ => cos θ, fun θ => sin θ, fun θ => cos θ ^ 2 - sin θ ^ 2,
    fun θ => 2 * cos θ * sin θ]

theorem tf_mem (a : Fin 5) : tf a ∈ T 2 := by
  fin_cases a
  · exact const_mem 1 2
  · have e : tf 1 = mono 1 0 := by
      funext θ
      simp [tf, mono]
    show tf 1 ∈ T 2
    rw [e]
    exact mono_mem (by norm_num)
  · have e : tf 2 = mono 0 1 := by
      funext θ
      simp [tf, mono]
    show tf 2 ∈ T 2
    rw [e]
    exact mono_mem (by norm_num)
  · have e : tf 3 = mono 2 0 - mono 0 2 := by
      funext θ
      simp [tf, mono]
    show tf 3 ∈ T 2
    rw [e]
    exact Submodule.sub_mem _ (mono_mem (by norm_num)) (mono_mem (by norm_num))
  · have e : tf 4 = (2 : ℝ) • mono 1 1 := by
      funext θ
      simp [tf, mono, mul_assoc]
    show tf 4 ∈ T 2
    rw [e]
    exact Submodule.smul_mem _ _ (mono_mem (by norm_num))

end

end F095
