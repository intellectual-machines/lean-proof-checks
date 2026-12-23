import F095.Certificate

/-!
Main theorem: the hyperbolicity cone is the projection of a homogeneous spectrahedron of
size `100` with `307` auxiliary variables (Theorem `thm:main` of the paper).
-/

namespace F095

noncomputable section

open Matrix Real

/-! ### Counting -/

theorem out_injective : Function.Injective out := by
  intro d d' hdd
  rcases d with (ij | ij) | i <;> rcases d' with (ij' | ij') | i'
  · simp only [out, Sum.elim_inl, Prod.mk.injEq, Sum.inl.injEq, and_true] at hdd
    rw [hdd]
  · simp [out] at hdd
  · fin_cases i' <;> simp [out] at hdd
  · simp [out] at hdd
  · simp only [out, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      and_true] at hdd
    rw [hdd]
  · fin_cases i' <;> simp [out] at hdd
  · fin_cases i <;> simp [out] at hdd
  · fin_cases i <;> simp [out] at hdd
  · fin_cases i <;> fin_cases i' <;> simp [out] at hdd ⊢

/-- The auxiliary coordinates of `Λ`: those not prescribed by the output equations. -/
abbrev Rest := {i : LIdx // i ∉ Set.range out}

theorem card_symIndex : Fintype.card SymIndex = 10 := by decide

theorem card_rest : Fintype.card Rest = 307 := by
  have h1 : Fintype.card {i : LIdx // i ∈ Set.range out} = Fintype.card Coord :=
    (Fintype.card_congr (Equiv.ofInjective out out_injective)).symm
  have h2 := Fintype.card_subtype_compl (fun i : LIdx => i ∈ Set.range out)
  have h3 : Fintype.card LIdx = 330 := by
    simp [Fintype.card_prod, Fintype.card_sum, card_symIndex]
  have h4 : Fintype.card Coord = 23 := by
    simp [Fintype.card_sum, card_symIndex]
  rw [h1, h3, h4] at h2
  exact h2

/-- An enumeration of the 307 auxiliary coordinates. -/
def restEquiv : Rest ≃ Fin 307 := Fintype.equivFinOfCardEq card_rest

/-- An enumeration of the rows of the moment matrix. -/
def hEquiv : HIdx ≃ Fin 100 :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_sum])

/-! ### Gluing output and auxiliary coordinates -/

open Classical in
/-- The functional with output coordinates `a` and auxiliary coordinates `b`. -/
def glue (a : Coord → ℝ) (b : Rest → ℝ) : LIdx → ℝ :=
  fun i => if h : i ∈ Set.range out then a h.choose else b ⟨i, h⟩

theorem glue_out (a : Coord → ℝ) (b : Rest → ℝ) (d : Coord) : glue a b (out d) = a d := by
  have h : out d ∈ Set.range out := ⟨d, rfl⟩
  simp only [glue, dif_pos h]
  exact congrArg a (out_injective h.choose_spec)

theorem glue_rest (a : Coord → ℝ) (b : Rest → ℝ) (i : Rest) : glue a b i.1 = b i := by
  simp only [glue, dif_neg i.2]

theorem glue_surj (a : Coord → ℝ) (lam : LIdx → ℝ) (h : ∀ d, lam (out d) = a d) :
    glue a (fun i => lam i.1) = lam := by
  funext i
  by_cases hi : i ∈ Set.range out
  · obtain ⟨d, rfl⟩ := hi
    rw [glue_out, h]
  · exact glue_rest a _ ⟨i, hi⟩

/-- `glue` as a linear map. -/
def glueL : ((Coord → ℝ) × (Rest → ℝ)) →ₗ[ℝ] (LIdx → ℝ) where
  toFun ab := glue ab.1 ab.2
  map_add' ab ab' := by
    funext i
    by_cases hi : i ∈ Set.range out
    · obtain ⟨d, rfl⟩ := hi
      simp only [Pi.add_apply, glue_out, Prod.fst_add]
    · have h1 := glue_rest (ab + ab').1 (ab + ab').2 ⟨i, hi⟩
      have h2 := glue_rest ab.1 ab.2 ⟨i, hi⟩
      have h3 := glue_rest ab'.1 ab'.2 ⟨i, hi⟩
      simp only at h1 h2 h3
      rw [Pi.add_apply, h1, h2, h3]
      rfl
  map_smul' c ab := by
    funext i
    by_cases hi : i ∈ Set.range out
    · obtain ⟨d, rfl⟩ := hi
      simp only [Pi.smul_apply, glue_out, Prod.smul_fst, RingHom.id_apply]
    · have h1 := glue_rest (c • ab).1 (c • ab).2 ⟨i, hi⟩
      have h2 := glue_rest ab.1 ab.2 ⟨i, hi⟩
      simp only at h1 h2
      rw [Pi.smul_apply, h1, h2]
      rfl

/-- The ambient coordinates as a linear map. -/
def coordinatesL : Ambient →ₗ[ℝ] (Coord → ℝ) where
  toFun := coordinates
  map_add' x x' := by
    funext d
    rcases d with (ij | ij) | i <;> rfl
  map_smul' c x := by
    funext d
    rcases d with (ij | ij) | i <;> rfl

/-! ### The moment matrix as a linear map into `Sym 100` -/

theorem momentH_symm (lam : LIdx → ℝ) (p q : HIdx) : momentH lam q p = momentH lam p q := by
  have e : gfun q p = gfun p q := by
    funext c θ
    have hs := (slicePencil_isHermitian θ (Pi.single c 1)).apply p.1 q.1
    simp only [star_trivial] at hs
    simp only [gfun, hs]
    ring
  simp only [momentH, e]

theorem momentH_add (lam lam' : LIdx → ℝ) : momentH (lam + lam') = momentH lam + momentH lam' := by
  ext p q
  simp only [momentH, lamFun_apply, Matrix.add_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem momentH_smul (c : ℝ) (lam : LIdx → ℝ) : momentH (c • lam) = c • momentH lam := by
  ext p q
  simp only [momentH, lamFun_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

/-- `Λ ↦ H(Λ)`, reindexed by `Fin 100`, as a linear map into symmetric matrices. -/
def momentL : (LIdx → ℝ) →ₗ[ℝ] Sym 100 where
  toFun lam := ⟨(momentH lam).submatrix hEquiv.symm hEquiv.symm, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact momentH_symm lam _ _⟩
  map_add' lam lam' := by
    apply Subtype.ext
    simp only [momentH_add, AddSubgroup.coe_add]
    rfl
  map_smul' c lam := by
    apply Subtype.ext
    simp only [momentH_smul, RingHom.id_apply, selfAdjoint.val_smul]
    rfl

theorem momentL_posSemidef (lam : LIdx → ℝ) :
    ((momentL lam : Sym 100) : Mat 100 ℝ).PosSemidef ↔ (momentH lam).PosSemidef :=
  Matrix.posSemidef_submatrix_equiv hEquiv.symm

/-! ### The main theorem -/

/-- The linear map `x ↦ Σ x_ν A_ν`. -/
def liftA : Ambient →ₗ[ℝ] Sym 100 :=
  momentL ∘ₗ glueL ∘ₗ LinearMap.inl ℝ (Coord → ℝ) (Rest → ℝ) ∘ₗ coordinatesL

/-- The linear map `v ↦ Σ v_j B_j`. -/
def liftB : (Fin 307 → ℝ) →ₗ[ℝ] Sym 100 :=
  momentL ∘ₗ glueL ∘ₗ LinearMap.inr ℝ (Coord → ℝ) (Rest → ℝ) ∘ₗ
    LinearMap.funLeft ℝ ℝ restEquiv

theorem liftA_add_liftB (x : Ambient) (v : Fin 307 → ℝ) :
    liftA x + liftB v = momentL (glue (coordinates x) (fun i => v (restEquiv i))) := by
  simp only [liftA, liftB, LinearMap.comp_apply, ← map_add]
  congr 1
  show glue _ _ = _
  simp [coordinatesL, LinearMap.funLeft]
  rfl

/-- Every `y ∈ ℝ³` lies on an angular plane. -/
theorem exists_slice (y : Fin 3 → ℝ) : ∃ θ η : ℝ, y = ![η * cos θ, η * sin θ, y 2] := by
  obtain ⟨θ, η, h1, h2⟩ := exists_polar (y 0) (y 1)
  refine ⟨θ, η, ?_⟩
  ext i
  fin_cases i
  · exact h1
  · exact h2
  · rfl

theorem mem_cone_iff_lift (x : Ambient) :
    x ∈ cone ↔ ∃ v : Fin 307 → ℝ,
      (((liftA x : Sym 100) : Mat 100 ℝ) + ((liftB v : Sym 100) : Mat 100 ℝ)).PosSemidef := by
  obtain ⟨⟨X, Z⟩, y⟩ := x
  obtain ⟨θ, η, hy⟩ := exists_slice y
  have hG : gram (cos θ) (sin θ) η (y 2) * (gram (cos θ) (sin θ) η (y 2))ᵀ = qMatrix y := by
    rw [gram_mul_transpose _ _ _ _ (cos_sq_add_sin_sq θ), ← hy]
  have hcoe : ∀ v : Fin 307 → ℝ,
      ((liftA ((X, Z), y) : Sym 100) : Mat 100 ℝ) + ((liftB v : Sym 100) : Mat 100 ℝ) =
        ((momentL (glue (coordinates ((X, Z), y)) (fun i => v (restEquiv i))) : Sym 100) :
          Mat 100 ℝ) := by
    intro v
    rw [← liftA_add_liftB]
    rfl
  constructor
  · intro hx
    rw [mem_cone_iff X Z y _ hG] at hx
    -- the evaluation functional at the slice point
    let w0 : SVar → ℝ := Sum.elim (Sum.elim (fun ij => (X : Mat 4 ℝ) ij.val.1 ij.val.2)
      (fun ij => (Z : Mat 4 ℝ) ij.val.1 ij.val.2)) ![η, y 2]
    have hpen : slicePencil θ w0 = pencil (X : Mat 4 ℝ) (Z : Mat 4 ℝ)
        (gram (cos θ) (sin θ) η (y 2)) := by
      simp only [slicePencil, w0, Sum.elim_inl, Sum.elim_inr]
      rw [symmetricCoordinates_entries _ (sym_transpose X),
        symmetricCoordinates_entries _ (sym_transpose Z)]
      rfl
    have hpt : ∀ d, (fun p : LIdx => w0 p.1 * tb p.2 θ) (out d) = coordinates ((X, Z), y) d := by
      intro d
      rw [eval_out]
      rcases d with (ij | ij) | i
      · rfl
      · rfl
      · have h3 := congrFun hy i
        fin_cases i
        · exact h3.symm
        · exact h3.symm
        · rfl
    have hpsd := lift_complete θ w0 (hpen ▸ hx)
    refine ⟨fun j => (fun p : LIdx => w0 p.1 * tb p.2 θ) (restEquiv.symm j).1, ?_⟩
    rw [hcoe, momentL_posSemidef]
    have hg : glue (coordinates ((X, Z), y))
        (fun i : Rest => (fun p : LIdx => w0 p.1 * tb p.2 θ) (restEquiv.symm (restEquiv i)).1) =
        fun p : LIdx => w0 p.1 * tb p.2 θ := by
      simp only [Equiv.symm_apply_apply]
      exact glue_surj (coordinates ((X, Z), y)) (fun p : LIdx => w0 p.1 * tb p.2 θ) hpt
    rw [hg]
    exact hpsd
  · rintro ⟨v, hv⟩
    rw [hcoe, momentL_posSemidef] at hv
    rw [mem_cone_iff X Z y _ hG]
    exact pencil_psd_of_moment _ hv X Z y (fun d => glue_out _ _ d) _ hG

/-- **Main theorem.** The closed hyperbolicity cone `K(p, e)` is a spectrahedral shadow:
there are linear maps `A : ℝ²³ → Sym¹⁰⁰` and `B : ℝ³⁰⁷ → Sym¹⁰⁰` with
`K = {x | ∃ v, A x + B v ⪰ 0}`. -/
theorem main_theorem :
    ∃ (A : Ambient →ₗ[ℝ] Sym 100) (B : (Fin 307 → ℝ) →ₗ[ℝ] Sym 100),
      cone = {x : Ambient | ∃ v : Fin 307 → ℝ,
        (((A x : Sym 100) : Mat 100 ℝ) + ((B v : Sym 100) : Mat 100 ℝ)).PosSemidef} :=
  ⟨liftA, liftB, Set.ext fun x => mem_cone_iff_lift x⟩

end

end F095

#print axioms F095.main_theorem
