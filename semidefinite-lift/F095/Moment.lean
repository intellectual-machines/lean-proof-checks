import F095.Gram
import F095.Trig

/-!
The finite matrix condition of Section 5 (`sec:lift`).

A linear functional `Λ` on the 330-dimensional space `𝓔` is given by its coordinates
`lam : SVar × TIdx → ℝ` (22 slice variables times the 15 basis functions of `𝒯₇`).
`momentH lam` is the `100 × 100` matrix `H(Λ)` of equation (moment-matrix).
We prove:

* `lift_complete`: an evaluation functional at a slice point with positive semidefinite
  slice pencil has `H(Λ) ⪰ 0`;
* `lift_sound`: if `H(Λ) ⪰ 0` then `Λ(qᵀ L_θ q) ≥ 0` for every test vector `q ∈ (𝒯₂)^20`,
  in the form needed later: whenever `qᵀ L_θ q` is a linear function of the slice point.
-/

namespace F095

noncomputable section

open Matrix Real

/-- The 22 slice variables: coordinates of `𝒳`, of `𝒵`, and `(η, ξ)`. -/
abbrev SVar := (SymIndex ⊕ SymIndex) ⊕ Fin 2

/-- The 330 coordinates of `Λ`. -/
abbrev LIdx := SVar × TIdx

/-- Index type of the moment matrix (size `20 · 5 = 100`). -/
abbrev HIdx := Idx20 × Fin 5

/-- The slice pencil `L_θ(𝒳, 𝒵, η, ξ)` in the slice coordinates `w`. -/
def slicePencil (θ : ℝ) (w : SVar → ℝ) : Matrix Idx20 Idx20 ℝ :=
  pencil (symmetricCoordinates fun ij => w (Sum.inl (Sum.inl ij)))
    (symmetricCoordinates fun ij => w (Sum.inl (Sum.inr ij)))
    (gram (cos θ) (sin θ) (w (Sum.inr 0)) (w (Sum.inr 1)))

/-- The ambient coordinates of the slice point `(𝒳, 𝒵, Y_θ(η, ξ))`. -/
def slicePoint (θ : ℝ) (w : SVar → ℝ) : Coord → ℝ :=
  Sum.elim (Sum.elim (fun ij => w (Sum.inl (Sum.inl ij))) (fun ij => w (Sum.inl (Sum.inr ij))))
    ![w (Sum.inr 0) * cos θ, w (Sum.inr 0) * sin θ, w (Sum.inr 1)]

/-- The 23 coordinates of `Λ` prescribed by the output equations (output):
`Λ(𝒳_ij)`, `Λ(𝒵_ij)`, `Λ(η cos θ)`, `Λ(η sin θ)`, `Λ(ξ)`. -/
def out : Coord → LIdx :=
  Sum.elim (Sum.elim (fun ij => (Sum.inl (Sum.inl ij), Sum.inl 0))
    (fun ij => (Sum.inl (Sum.inr ij), Sum.inl 0)))
    ![(Sum.inr 0, Sum.inl 1), (Sum.inr 0, Sum.inr 0), (Sum.inr 1, Sum.inl 0)]

/-! ### Linearity of the pencil -/

theorem symmetricCoordinates_add (f g : SymIndex → ℝ) :
    symmetricCoordinates (fun ij => f ij + g ij) =
      symmetricCoordinates f + symmetricCoordinates g := by
  ext i j
  simp only [symmetricCoordinates, Matrix.add_apply]
  split_ifs <;> rfl

theorem symmetricCoordinates_smul (a : ℝ) (f : SymIndex → ℝ) :
    symmetricCoordinates (fun ij => a * f ij) = a • symmetricCoordinates f := by
  ext i j
  simp only [symmetricCoordinates, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

theorem symmetricCoordinates_transpose (f : SymIndex → ℝ) :
    (symmetricCoordinates f)ᵀ = symmetricCoordinates f := by
  ext i j
  simp only [symmetricCoordinates, Matrix.transpose_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · have : i = j := le_antisymm h2 h1
    subst this
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_total i j) (by tauto)

theorem bStack_add (G G' : Matrix (Fin 3) (Fin 4) ℝ) :
    bStack (G + G') = bStack G + bStack G' := by
  ext ⟨i, j⟩ k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [bStack, bMat, add_comm]

theorem bStack_smul (a : ℝ) (G : Matrix (Fin 3) (Fin 4) ℝ) :
    bStack (a • G) = a • bStack G := by
  ext ⟨i, j⟩ k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [bStack, bMat]

theorem pencil_add (X X' Z Z' : Mat 4 ℝ) (G G' : Matrix (Fin 3) (Fin 4) ℝ) :
    pencil (X + X') (Z + Z') (G + G') = pencil X Z G + pencil X' Z' G' := by
  unfold pencil
  rw [bStack_add, Matrix.transpose_add, Matrix.fromBlocks_add]
  congr 1
  exact Matrix.blockDiagonal_add (fun _ : Fin 4 => X) (fun _ => X')

theorem pencil_smul (a : ℝ) (X Z : Mat 4 ℝ) (G : Matrix (Fin 3) (Fin 4) ℝ) :
    pencil (a • X) (a • Z) (a • G) = a • pencil X Z G := by
  unfold pencil
  rw [bStack_smul, Matrix.transpose_smul, Matrix.fromBlocks_smul]
  congr 1
  exact Matrix.blockDiagonal_smul a (fun _ : Fin 4 => X)

theorem gram_add (c s η ξ η' ξ' : ℝ) :
    gram c s (η + η') (ξ + ξ') = gram c s η ξ + gram c s η' ξ' := by
  simp only [gram, add_smul]
  abel

theorem gram_smul (c s a η ξ : ℝ) : gram c s (a * η) (a * ξ) = a • gram c s η ξ := by
  simp only [gram, mul_smul, smul_add]

/-- The slice pencil as a linear map in the slice coordinates. -/
def slicePencilL (θ : ℝ) : (SVar → ℝ) →ₗ[ℝ] Matrix Idx20 Idx20 ℝ where
  toFun := slicePencil θ
  map_add' w w' := by
    simp only [slicePencil, Pi.add_apply]
    rw [symmetricCoordinates_add, symmetricCoordinates_add, gram_add, pencil_add]
  map_smul' a w := by
    simp only [slicePencil, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [symmetricCoordinates_smul, symmetricCoordinates_smul, gram_smul, pencil_smul]

theorem slicePencil_sum (θ : ℝ) (w : SVar → ℝ) :
    slicePencil θ w = ∑ c, w c • slicePencil θ (Pi.single c 1) := by
  have hw : w = ∑ c, w c • (Pi.single c (1 : ℝ) : SVar → ℝ) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro c _ hc
      simp [Pi.single_apply, Ne.symm hc]
    · simp
  have h := map_sum (slicePencilL θ) (fun c => w c • (Pi.single c (1 : ℝ) : SVar → ℝ))
    Finset.univ
  rw [← hw] at h
  simp only [map_smul] at h
  exact h

theorem slicePencil_isHermitian (θ : ℝ) (w : SVar → ℝ) : (slicePencil θ w).IsHermitian :=
  pencil_isHermitian _ _ (symmetricCoordinates_transpose _) (symmetricCoordinates_transpose _) _

theorem slicePoint_single (θ : ℝ) (c : SVar) (d : Coord) :
    slicePoint θ (Pi.single c 1) d = if (out d).1 = c then tb (out d).2 θ else 0 := by
  rcases d with (ij | ij) | i
  · simp [slicePoint, out, tb, Pi.single_apply]
  · simp [slicePoint, out, tb, Pi.single_apply]
  · fin_cases i <;> simp [slicePoint, out, tb, Pi.single_apply]

/-! ### The functional and the moment matrix -/

/-- The functional `Λ` with coordinates `lam`, applied to an element of `𝓔` given by its 22
coefficient functions. -/
def lamFun (lam : LIdx → ℝ) : (SVar → ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun E := ∑ c, ∑ k, lam (c, k) * tcoord k (E c)
  map_add' E E' := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a E := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

theorem lamFun_apply (lam : LIdx → ℝ) (E : SVar → ℝ → ℝ) :
    lamFun lam E = ∑ c, ∑ k, lam (c, k) * tcoord k (E c) := rfl

/-- The element `f_a f_b (L_θ)_{ij}` of `𝓔`. -/
def gfun (p q : HIdx) : SVar → ℝ → ℝ :=
  fun c θ => tf p.2 θ * tf q.2 θ * slicePencil θ (Pi.single c 1) p.1 q.1

/-- The moment matrix `H(Λ)` of equation (moment-matrix). -/
def momentH (lam : LIdx → ℝ) : Matrix HIdx HIdx ℝ :=
  fun p q => lamFun lam (gfun p q)

theorem lamFun_basis (lam : LIdx → ℝ) (c0 : SVar) (k0 : TIdx) :
    lamFun lam (fun c => if c0 = c then tb k0 else 0) = lam (c0, k0) := by
  rw [lamFun_apply, Finset.sum_eq_single c0]
  · rw [Finset.sum_eq_single k0]
    · simp [tcoord_tb]
    · intro k _ hk
      simp [tcoord_tb, hk]
    · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-! ### Membership of the entries in `𝒯₇` -/

theorem gramU_form (x : Fin 3) (k : Fin 4) : ∃ a b p q r t : ℝ, ∀ c s : ℝ,
    gramU c s x k = a * c + b * s + p * (c ^ 2 * s) + q * s ^ 3 + r * c ^ 3 + t * (c * s ^ 2) := by
  fin_cases x <;> fin_cases k
  · exact ⟨-1, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 1, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 1, -1, 0, 0, fun c s => by simp [gramU]; ring⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 0, 0, 0, -2, fun c s => by simp [gramU]; ring⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩
  · exact ⟨0, 0, 0, 0, 1, -1, fun c s => by simp [gramU]; ring⟩
  · exact ⟨0, 0, -2, 0, 0, 0, fun c s => by simp [gramU]; ring⟩
  · exact ⟨0, 0, 0, 0, 0, 0, fun c s => by simp [gramU]⟩

theorem gram_entry_mem (η ξ : ℝ) (x : Fin 3) (k : Fin 4) :
    (fun θ => gram (cos θ) (sin θ) η ξ x k) ∈ T 3 := by
  obtain ⟨a, b, p, q, r, t, h⟩ := gramU_form x k
  have e : (fun θ => gram (cos θ) (sin θ) η ξ x k) =
      (η * a) • mono 1 0 + (η * b) • mono 0 1 + (η * p) • mono 2 1 + (η * q) • mono 0 3 +
        (η * r) • mono 3 0 + (η * t) • mono 1 2 + (fun _ => ξ * gramV x k) := by
    funext θ
    simp only [gram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h, mono, Pi.add_apply,
      Pi.smul_apply]
    ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_) (const_mem _ _)
  all_goals exact Submodule.smul_mem _ _ (mono_mem (by norm_num))

theorem bStack_entry_mem (η ξ : ℝ) (p : Fin 4 × Fin 4) (b : Fin 4) :
    (fun θ => bStack (gram (cos θ) (sin θ) η ξ) p b) ∈ T 3 := by
  obtain ⟨a, k⟩ := p
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · simpa [bStack, bMat] using const_mem 0 3
  · simpa [bStack, bMat] using gram_entry_mem η ξ b k
  · have h := Submodule.neg_mem _ (gram_entry_mem η ξ a k)
    simp only [bStack, bMat, Fin.cases_succ, Fin.cases_zero]
    exact h
  · simpa [bStack, bMat] using const_mem 0 3

theorem slicePencil_entry_mem (w : SVar → ℝ) (i j : Idx20) :
    (fun θ => slicePencil θ w i j) ∈ T 3 := by
  rcases i with p | a <;> rcases j with q | b
  · exact const_mem _ 3
  · exact bStack_entry_mem _ _ p b
  · exact bStack_entry_mem _ _ q a
  · exact const_mem _ 3

theorem gfun_mem (p q : HIdx) (c : SVar) : gfun p q c ∈ Submodule.span ℝ (Set.range tb) := by
  have h : tf p.2 * tf q.2 * (fun θ => slicePencil θ (Pi.single c 1) p.1 q.1) ∈ T (2 + 2 + 3) :=
    T_mul_mem (T_mul_mem (tf_mem _) (tf_mem _)) (slicePencil_entry_mem _ _ _)
  exact T7_le h

/-! ### Completeness: evaluation functionals -/

theorem lamFun_eval (θ0 : ℝ) (w0 : SVar → ℝ) (E : SVar → ℝ → ℝ)
    (hE : ∀ c, E c ∈ Submodule.span ℝ (Set.range tb)) :
    lamFun (fun p => w0 p.1 * tb p.2 θ0) E = ∑ c, w0 c * E c θ0 := by
  rw [lamFun_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_tcoord (E c) (hE c) θ0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The matrix `f(θ₀) ⊗ I₂₀`. -/
def evalMat (θ0 : ℝ) : Matrix Idx20 HIdx ℝ := fun i p => if i = p.1 then tf p.2 θ0 else 0

theorem momentH_eval (θ0 : ℝ) (w0 : SVar → ℝ) :
    momentH (fun p => w0 p.1 * tb p.2 θ0) =
      (evalMat θ0)ᴴ * slicePencil θ0 w0 * evalMat θ0 := by
  ext p q
  have hL : momentH (fun p => w0 p.1 * tb p.2 θ0) p q =
      tf p.2 θ0 * tf q.2 θ0 * slicePencil θ0 w0 p.1 q.1 := by
    rw [momentH, lamFun_eval θ0 w0 _ (gfun_mem p q), slicePencil_sum θ0 w0, Matrix.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [gfun, Matrix.smul_apply, smul_eq_mul]
    ring
  have hR : ((evalMat θ0)ᴴ * slicePencil θ0 w0 * evalMat θ0) p q =
      tf p.2 θ0 * slicePencil θ0 w0 p.1 q.1 * tf q.2 θ0 := by
    simp [Matrix.mul_apply, evalMat, Matrix.conjTranspose_apply]
  rw [hL, hR]
  ring

/-- Evaluation at a slice point with positive semidefinite pencil is feasible. -/
theorem lift_complete (θ0 : ℝ) (w0 : SVar → ℝ) (h : (slicePencil θ0 w0).PosSemidef) :
    (momentH (fun p => w0 p.1 * tb p.2 θ0)).PosSemidef := by
  rw [momentH_eval]
  exact h.conjTranspose_mul_mul_same _

theorem eval_out (θ0 : ℝ) (w0 : SVar → ℝ) (d : Coord) :
    (fun p : LIdx => w0 p.1 * tb p.2 θ0) (out d) = slicePoint θ0 w0 d := by
  rcases d with (ij | ij) | i
  · simp [slicePoint, out, tb]
  · simp [slicePoint, out, tb]
  · fin_cases i <;> simp [slicePoint, out, tb]

/-! ### Soundness: testing against `(𝒯₂)^20` -/

/-- If `H(Λ) ⪰ 0` and the test vector `q = Σ_a t_{·,a} f_a` satisfies
`qᵀ L_θ q = Ψ(slice point)` identically for a linear functional `Ψ`, then `Ψ ≥ 0` at the
point whose coordinates are the output coordinates of `Λ`. -/
theorem lift_sound (lam : LIdx → ℝ) (h : (momentH lam).PosSemidef) (t : HIdx → ℝ)
    (Ψ : (Coord → ℝ) →ₗ[ℝ] ℝ)
    (hq : ∀ (θ : ℝ) (w : SVar → ℝ),
      ∑ p, ∑ q, t p * t q * (tf p.2 θ * tf q.2 θ * slicePencil θ w p.1 q.1) =
        Ψ (slicePoint θ w)) :
    0 ≤ Ψ (fun d => lam (out d)) := by
  have h1 := h.dotProduct_mulVec_nonneg t
  have h2 : star t ⬝ᵥ (momentH lam *ᵥ t) =
      lamFun lam (∑ p, ∑ q, (t p * t q) • gfun p q) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, momentH, map_sum, map_smul,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h3 : (∑ p, ∑ q, (t p * t q) • gfun p q) =
      ∑ d, Ψ (fun j => if d = j then 1 else 0) •
        (fun c => if (out d).1 = c then tb (out d).2 else 0) := by
    funext c θ
    have e := hq θ (Pi.single c 1)
    rw [LinearMap.pi_apply_eq_sum_univ Ψ] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gfun]
    rw [e]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [slicePoint_single, mul_comm]
    split_ifs <;> simp
  rw [h2, h3, map_sum] at h1
  rw [LinearMap.pi_apply_eq_sum_univ Ψ]
  refine h1.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, lamFun_basis, smul_eq_mul, smul_eq_mul, mul_comm]

end

end F095
