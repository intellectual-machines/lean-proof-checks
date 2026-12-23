import F095.Matching
import F095.Moment

/-!
The converse direction of Proposition `prop:lift`.

From `H(Λ) ⪰ 0` we derive `X ⪰ 0` and the scalar certificate (certificate) of the paper by
testing against the vectors supplied by the matching lemma, and then conclude that the slice
pencil at the output point is positive semidefinite.

Deviation from the paper: instead of the kernel/range argument and the pseudo-inverse
`X^†`, we apply the certificate with `D = (X + ε I)⁻¹` and let `ε → 0`.
-/

namespace F095

noncomputable section

open Matrix Real

/-- The matrix `J_u = (u', -u₀ I₃)` of equation (BJ). -/
def jMat (u : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  fun k j => Fin.cases (u k.succ) (fun l => if k = l then -u 0 else 0) j

/-- `B(r_j) u = J_uᵀ r_j`, for all columns at once. -/
theorem bStack_mulVec (G : Matrix (Fin 3) (Fin 4) ℝ) (u : Fin 4 → ℝ) (i j : Fin 4) :
    (bStack G *ᵥ u) (i, j) = ((jMat u)ᵀ * G) i j := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Matrix.mulVec, dotProduct, bStack, bMat, jMat, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.cases_zero]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  · simp only [Matrix.mulVec, dotProduct, bStack, bMat, jMat, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.cases_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro b _ hb
      simp [hb]
    · simp

theorem trace_transpose_mul (C M : Matrix (Fin 3) (Fin 4) ℝ) :
    Matrix.trace (Cᵀ * M) = ∑ i, ∑ j, M i j * C i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The quadratic form of the slice pencil. -/
theorem pencil_quadform (X Z : Mat 4 ℝ) (G : Matrix (Fin 3) (Fin 4) ℝ) (A : Mat 4 ℝ)
    (u : Fin 4 → ℝ) :
    (Sum.elim (fun p : Fin 4 × Fin 4 => A p.1 p.2) u) ⬝ᵥ
        (pencil X Z G *ᵥ Sum.elim (fun p : Fin 4 × Fin 4 => A p.1 p.2) u) =
      Matrix.trace (Aᵀ * X * A) + 2 * Matrix.trace (Aᵀ * ((jMat u)ᵀ * G)) + u ⬝ᵥ Z *ᵥ u := by
  have t1 : (fun p : Fin 4 × Fin 4 => A p.1 p.2) ⬝ᵥ
      ((Matrix.blockDiagonal fun _ : Fin 4 => X) *ᵥ fun p : Fin 4 × Fin 4 => A p.1 p.2) =
        Matrix.trace (Aᵀ * X * A) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ i : Fin 4, (∑ j : Fin 4, ∑ k' : Fin 4, (if k = k' then X i j else 0) * A j k') =
        ∑ j : Fin 4, X i j * A j k := fun i => by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp only [e, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have t2 : (fun p : Fin 4 × Fin 4 => A p.1 p.2) ⬝ᵥ (bStack G *ᵥ u) =
      Matrix.trace (Aᵀ * ((jMat u)ᵀ * G)) := by
    simp only [dotProduct, Fintype.sum_prod_type, bStack_mulVec, Matrix.trace, Matrix.diag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]
  have t3 : u ⬝ᵥ ((bStack G)ᵀ *ᵥ fun p : Fin 4 × Fin 4 => A p.1 p.2) =
      (fun p : Fin 4 × Fin 4 => A p.1 p.2) ⬝ᵥ (bStack G *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  unfold pencil
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    dotProduct_add, dotProduct_add, t1, t3, t2]
  ring

/-- The quadratic form at the test vector built from a matrix `C`. -/
theorem quadform_test (X Z D : Mat 4 ℝ) (hD : Dᵀ = D) (G C : Matrix (Fin 3) (Fin 4) ℝ)
    (u : Fin 4 → ℝ) :
    Matrix.trace ((-(D * (jMat u)ᵀ * C))ᵀ * X * (-(D * (jMat u)ᵀ * C))) +
        2 * Matrix.trace ((-(D * (jMat u)ᵀ * C))ᵀ * ((jMat u)ᵀ * G)) + u ⬝ᵥ Z *ᵥ u =
      u ⬝ᵥ Z *ᵥ u + Matrix.trace (jMat u * D * X * D * (jMat u)ᵀ * (C * Cᵀ)) -
        2 * ∑ i, ∑ j, (jMat u * D * (jMat u)ᵀ * G) i j * C i j := by
  have hA : (-(D * (jMat u)ᵀ * C))ᵀ = -(Cᵀ * jMat u * D) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD, Matrix.mul_assoc]
  have h1 : Matrix.trace (-(Cᵀ * jMat u * D) * X * (-(D * (jMat u)ᵀ * C))) =
      Matrix.trace (jMat u * D * X * D * (jMat u)ᵀ * (C * Cᵀ)) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have e : Cᵀ * jMat u * D * X * (D * (jMat u)ᵀ * C) =
        Cᵀ * (jMat u * D * X * D * (jMat u)ᵀ * C) := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc (jMat u * D * X * D * (jMat u)ᵀ)]
  have h2 : Matrix.trace (-(Cᵀ * jMat u * D) * ((jMat u)ᵀ * G)) =
      -∑ i, ∑ j, (jMat u * D * (jMat u)ᵀ * G) i j * C i j := by
    rw [Matrix.neg_mul, Matrix.trace_neg]
    have e : Cᵀ * jMat u * D * ((jMat u)ᵀ * G) = Cᵀ * (jMat u * D * (jMat u)ᵀ * G) := by
      simp only [Matrix.mul_assoc]
    rw [e, trace_transpose_mul]
  rw [hA, h1, h2]
  ring

/-! ### Test vectors -/

/-- Conversion of the double sum in `lift_sound` into a quadratic form. -/
theorem quadform_eq (t : HIdx → ℝ) (θ : ℝ) (M : Matrix Idx20 Idx20 ℝ) :
    ∑ p, ∑ q, t p * t q * (tf p.2 θ * tf q.2 θ * M p.1 q.1) =
      (fun i => ∑ a, t (i, a) * tf a θ) ⬝ᵥ (M *ᵥ fun i => ∑ a, t (i, a) * tf a θ) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The coefficients of the test vector `q = (-D J_uᵀ b_j(θ))_j ⊕ u`, where
`C(θ) = C0 + cos 2θ C1 + sin 2θ C2`. -/
def testVec (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (C0 C1 C2 : Matrix (Fin 3) (Fin 4) ℝ) : HIdx → ℝ :=
  fun p => Sum.elim
    (fun ij : Fin 4 × Fin 4 => ![-(D * (jMat u)ᵀ * C0) ij.1 ij.2, 0, 0,
      -(D * (jMat u)ᵀ * C1) ij.1 ij.2, -(D * (jMat u)ᵀ * C2) ij.1 ij.2] p.2)
    (fun i : Fin 4 => ![u i, 0, 0, 0, 0] p.2) p.1

theorem testVec_eval (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (C0 C1 C2 : Matrix (Fin 3) (Fin 4) ℝ)
    (θ : ℝ) :
    (fun i => ∑ a, testVec u D C0 C1 C2 (i, a) * tf a θ) =
      Sum.elim (fun p : Fin 4 × Fin 4 => (-(D * (jMat u)ᵀ *
        (C0 + (cos θ ^ 2 - sin θ ^ 2) • C1 + (2 * cos θ * sin θ) • C2))) p.1 p.2) u := by
  funext i
  rcases i with ⟨i, j⟩ | i
  · simp only [testVec, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_five, tf, Matrix.mul_add,
      Matrix.mul_smul, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp
    ring
  · simp only [testVec, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_five, tf]
    simp

/-- The test vector supported on the first top block. -/
def topVec (a : Fin 4 → ℝ) : HIdx → ℝ :=
  fun p => Sum.elim (fun ij : Fin 4 × Fin 4 => if ij.2 = 0 ∧ p.2 = 0 then a ij.1 else 0)
    (fun _ : Fin 4 => 0) p.1

theorem topVec_eval (a : Fin 4 → ℝ) (θ : ℝ) :
    (fun i => ∑ b, topVec a (i, b) * tf b θ) =
      Sum.elim (fun p : Fin 4 × Fin 4 =>
        (Matrix.of fun i j : Fin 4 => if j = 0 then a i else 0) p.1 p.2)
        (0 : Fin 4 → ℝ) := by
  funext i
  rcases i with ⟨i, j⟩ | i
  · simp only [topVec, Sum.elim_inl, Fin.sum_univ_five, tf, Matrix.of_apply]
    by_cases hj : j = 0 <;> simp [hj]
  · simp [topVec]

theorem jMat_zero : jMat 0 = 0 := by
  ext k j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [jMat]

theorem trace_top (a : Fin 4 → ℝ) (X : Mat 4 ℝ) :
    Matrix.trace ((Matrix.of fun i j : Fin 4 => if j = 0 then a i else 0)ᵀ * X *
      (Matrix.of fun i j : Fin 4 => if j = 0 then a i else 0)) = a ⬝ᵥ X *ᵥ a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro b _ hb
    simp [hb]
  · simp

/-! ### Linear functionals of the output point -/

theorem qPol_add (y y' z : Fin 3 → ℝ) :
    qPol (fun i => y i + y' i) z = qPol y z + qPol y' z := by
  ext i j
  by_cases h : i = j <;> simp [qPol, qMatrix, h] <;> ring

theorem qPol_smul (a : ℝ) (y z : Fin 3 → ℝ) : qPol (fun i => a * y i) z = a • qPol y z := by
  ext i j
  by_cases h : i = j <;> simp [qPol, qMatrix, h] <;> ring

theorem qPol_self (y : Fin 3 → ℝ) : qPol y y = qMatrix y := by
  ext i j
  by_cases h : i = j <;> simp [qPol, qMatrix, h] <;> ring

/-- The left side of the certificate (certificate). -/
def certFun (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (z : Fin 3 → ℝ) (X Z : Mat 4 ℝ) (y : Fin 3 → ℝ) : ℝ :=
  u ⬝ᵥ Z *ᵥ u + Matrix.trace (jMat u * D * X * D * (jMat u)ᵀ * qMatrix z) -
    2 * Matrix.trace (jMat u * D * (jMat u)ᵀ * qPol y z)

theorem certFun_add (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (z : Fin 3 → ℝ) (X X' Z Z' : Mat 4 ℝ)
    (y y' : Fin 3 → ℝ) :
    certFun u D z (X + X') (Z + Z') (fun i => y i + y' i) =
      certFun u D z X Z y + certFun u D z X' Z' y' := by
  simp only [certFun, qPol_add, Matrix.add_mulVec, dotProduct_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_add]
  ring

theorem certFun_smul (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (z : Fin 3 → ℝ) (a : ℝ) (X Z : Mat 4 ℝ)
    (y : Fin 3 → ℝ) :
    certFun u D z (a • X) (a • Z) (fun i => a * y i) = a * certFun u D z X Z y := by
  simp only [certFun, qPol_smul, Matrix.smul_mulVec, dotProduct_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The certificate as a linear functional of the 23 ambient coordinates. -/
def certL (u : Fin 4 → ℝ) (D : Mat 4 ℝ) (z : Fin 3 → ℝ) : (Coord → ℝ) →ₗ[ℝ] ℝ where
  toFun v := certFun u D z (symmetricCoordinates fun ij => v (Sum.inl (Sum.inl ij)))
    (symmetricCoordinates fun ij => v (Sum.inl (Sum.inr ij))) (fun i => v (Sum.inr i))
  map_add' v v' := by
    simp only [Pi.add_apply]
    rw [symmetricCoordinates_add, symmetricCoordinates_add, certFun_add]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [symmetricCoordinates_smul, symmetricCoordinates_smul, certFun_smul]

/-- The quadratic form of the `X` block as a linear functional of the ambient coordinates. -/
def topL (a : Fin 4 → ℝ) : (Coord → ℝ) →ₗ[ℝ] ℝ where
  toFun v := a ⬝ᵥ (symmetricCoordinates fun ij => v (Sum.inl (Sum.inl ij))) *ᵥ a
  map_add' v v' := by
    simp only [Pi.add_apply]
    rw [symmetricCoordinates_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [symmetricCoordinates_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### Consequences of `H(Λ) ⪰ 0` -/

theorem top_nonneg (lam : LIdx → ℝ) (h : (momentH lam).PosSemidef) (a : Fin 4 → ℝ) :
    0 ≤ topL a (fun d => lam (out d)) := by
  apply lift_sound lam h (topVec a) (topL a)
  intro θ w
  rw [quadform_eq, topVec_eval, slicePencil, pencil_quadform, jMat_zero]
  have e := trace_top a (symmetricCoordinates fun ij => w (Sum.inl (Sum.inl ij)))
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, mul_zero,
    add_zero, Matrix.mulVec_zero, dotProduct_zero]
  exact e

/-- The certificate (certificate) of the paper, for `(z₁, z₂) ≠ (0, 0)`. -/
theorem certificate (lam : LIdx → ℝ) (h : (momentH lam).PosSemidef) (u : Fin 4 → ℝ)
    (D : Mat 4 ℝ) (hD : Dᵀ = D) (z : Fin 3 → ℝ) (hz : z 0 ≠ 0 ∨ z 1 ≠ 0) :
    0 ≤ certL u D z (fun d => lam (out d)) := by
  have hS : (jMat u * D * (jMat u)ᵀ)ᵀ = jMat u * D * (jMat u)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
      Matrix.mul_assoc]
  obtain ⟨C0, C1, C2, hC⟩ := matching (jMat u * D * (jMat u)ᵀ) hS z hz
  apply lift_sound lam h (testVec u D C0 C1 C2) (certL u D z)
  intro θ w
  obtain ⟨hgram, hpair⟩ := hC (cos θ) (sin θ) (cos_sq_add_sin_sq θ)
  rw [quadform_eq, testVec_eval, slicePencil, pencil_quadform, quadform_test _ _ _ hD, hgram,
    hpair (w (Sum.inr 0)) (w (Sum.inr 1))]
  rfl

/-! ### From the certificate to the slice pencil -/

theorem symmetricCoordinates_entries (M : Mat 4 ℝ) (hM : Mᵀ = M) :
    symmetricCoordinates (fun ij => M ij.1.1 ij.1.2) = M := by
  ext i j
  simp only [symmetricCoordinates]
  split_ifs with h
  · rfl
  · exact congrFun (congrFun hM i) j

theorem certFun_continuous (u : Fin 4 → ℝ) (D X Z : Mat 4 ℝ) (y : Fin 3 → ℝ)
    (f : ℝ → Fin 3 → ℝ) (hf : Continuous f) :
    Continuous fun ε => certFun u D (f ε) X Z y := by
  have hq : ∀ g : ℝ → Fin 3 → ℝ, Continuous g → Continuous fun ε => qMatrix (g ε) := by
    intro g hg
    refine continuous_matrix fun i j => ?_
    simp only [qMatrix]
    split_ifs <;> fun_prop
  have h1 := hq f hf
  have h2 := hq (fun ε => y + f ε) (by fun_prop)
  have hA : Continuous fun ε =>
      Matrix.trace (jMat u * D * X * D * (jMat u)ᵀ * qMatrix (f ε)) :=
    (continuous_const.matrix_mul h1).matrix_trace
  have hB : Continuous fun ε => Matrix.trace (jMat u * D * (jMat u)ᵀ * qPol y (f ε)) := by
    unfold qPol
    exact (continuous_const.matrix_mul
      (((h2.sub continuous_const).sub h1).const_smul (1 / 2 : ℝ))).matrix_trace
  exact (continuous_const.add hA).sub (continuous_const.mul hB)

theorem scalar_limit (q N : ℝ) (hN : 0 ≤ N) (h : ∀ ε : ℝ, 0 < ε → 0 ≤ q + ε * N) : 0 ≤ q := by
  by_contra hneg
  push Not at hneg
  have hpos : 0 < -q / (2 * (N + 1)) := div_pos (by linarith) (by linarith)
  have h1 := h _ hpos
  have e : -q / (2 * (N + 1)) * (2 * (N + 1)) = -q := div_mul_cancel₀ _ (by linarith)
  nlinarith

theorem la_step (X Dm B A : Mat 4 ℝ) (ε r : ℝ) (hXD : (X + ε • (1 : Mat 4 ℝ)) * Dm = 1)
    (hDX : Dm * (X + ε • (1 : Mat 4 ℝ)) = 1) (hDt : Dmᵀ = Dm)
    (hP : 0 ≤ Matrix.trace ((A + Dm * B)ᵀ * (X + ε • (1 : Mat 4 ℝ)) * (A + Dm * B)))
    (hH : 0 ≤ Matrix.trace ((Dm * B)ᵀ * X * (Dm * B)) - 2 * Matrix.trace ((Dm * B)ᵀ * B) + r)
    (hE : 0 ≤ Matrix.trace ((Dm * B)ᵀ * (Dm * B))) (hε : 0 ≤ ε) :
    0 ≤ Matrix.trace (Aᵀ * X * A) + 2 * Matrix.trace (Aᵀ * B) + r +
      ε * Matrix.trace (Aᵀ * A) := by
  have h1 : (X + ε • (1 : Mat 4 ℝ)) * (Dm * B) = B := by
    rw [← Matrix.mul_assoc, hXD, Matrix.one_mul]
  have h2 : (Dm * B)ᵀ * (X + ε • (1 : Mat 4 ℝ)) = Bᵀ := by
    rw [Matrix.transpose_mul, hDt, Matrix.mul_assoc, hDX, Matrix.mul_one]
  generalize Dm * B = E at h1 h2 hP hH hE
  have eP : Matrix.trace ((A + E)ᵀ * (X + ε • (1 : Mat 4 ℝ)) * (A + E)) =
      Matrix.trace (Aᵀ * X * A) + ε * Matrix.trace (Aᵀ * A) + Matrix.trace (Aᵀ * B) +
        Matrix.trace (Bᵀ * A) + Matrix.trace (Eᵀ * B) := by
    have e : (A + E)ᵀ * (X + ε • (1 : Mat 4 ℝ)) * (A + E) =
        Aᵀ * (X + ε • (1 : Mat 4 ℝ)) * A + Aᵀ * ((X + ε • (1 : Mat 4 ℝ)) * E) +
          (Eᵀ * (X + ε • (1 : Mat 4 ℝ))) * A + Eᵀ * ((X + ε • (1 : Mat 4 ℝ)) * E) := by
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [e, h1, h2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have eH : Matrix.trace (Eᵀ * X * E) = Matrix.trace (Eᵀ * B) - ε * Matrix.trace (Eᵀ * E) := by
    have h1' : X * E = B - ε • E := by
      have h3 := h1
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h3
      exact eq_sub_of_add_eq h3
    rw [Matrix.mul_assoc, h1', Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
  have eBA : Matrix.trace (Bᵀ * A) = Matrix.trace (Aᵀ * B) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [eP, eBA] at hP
  rw [eH] at hH
  nlinarith [mul_nonneg hε hE]

theorem la_core (X : Mat 4 ℝ) (hX : X.PosSemidef) (B : Mat 4 ℝ) (r : ℝ)
    (H : ∀ D : Mat 4 ℝ, Dᵀ = D →
      0 ≤ Matrix.trace ((D * B)ᵀ * X * (D * B)) - 2 * Matrix.trace ((D * B)ᵀ * B) + r)
    (A : Mat 4 ℝ) :
    0 ≤ Matrix.trace (Aᵀ * X * A) + 2 * Matrix.trace (Aᵀ * B) + r := by
  have hN : 0 ≤ Matrix.trace (Aᵀ * A) := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine scalar_limit _ _ hN fun ε hε => ?_
  have hXt : Xᵀ = X := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hX.1.eq
  have hXet : (X + ε • (1 : Mat 4 ℝ))ᵀ = X + ε • (1 : Mat 4 ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hXt]
  have hPD : (X + ε • (1 : Mat 4 ℝ)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hXet]
    · intro x hx
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have h1 := hX.dotProduct_mulVec_nonneg x
      have h2 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
      nlinarith [mul_pos hε h2]
  have hdet : IsUnit (X + ε • (1 : Mat 4 ℝ)).det := (Matrix.isUnit_iff_isUnit_det _).1 hPD.isUnit
  have hXD := Matrix.mul_nonsing_inv _ hdet
  have hDX := Matrix.nonsing_inv_mul _ hdet
  have hDt : ((X + ε • (1 : Mat 4 ℝ))⁻¹)ᵀ = (X + ε • (1 : Mat 4 ℝ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hXet]
  refine la_step X _ B A ε r hXD hDX hDt ?_ (H _ hDt) ?_ hε.le
  · have h := (hPD.posSemidef.conjTranspose_mul_mul_same
      (A + (X + ε • (1 : Mat 4 ℝ))⁻¹ * B)).trace_nonneg
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := (Matrix.posSemidef_conjTranspose_mul_self
      ((X + ε • (1 : Mat 4 ℝ))⁻¹ * B)).trace_nonneg
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- Converse direction of Proposition `prop:lift`: a feasible functional whose output
coordinates are those of `(X, Z, y)` forces the slice pencil of `(X, Z, y)` to be positive
semidefinite, for any Gram factor `G` of `Q(y)`. -/
theorem pencil_psd_of_moment (lam : LIdx → ℝ) (h : (momentH lam).PosSemidef) (X Z : Sym 4)
    (y : Fin 3 → ℝ) (hx : ∀ d, lam (out d) = coordinates ((X, Z), y) d)
    (G : Matrix (Fin 3) (Fin 4) ℝ) (hG : G * Gᵀ = qMatrix y) :
    (pencil (X : Mat 4 ℝ) (Z : Mat 4 ℝ) G).PosSemidef := by
  have hlam : (fun d => lam (out d)) = coordinates ((X, Z), y) := funext hx
  have hXe : symmetricCoordinates (fun ij => coordinates ((X, Z), y) (Sum.inl (Sum.inl ij))) =
      (X : Mat 4 ℝ) := symmetricCoordinates_entries _ (sym_transpose X)
  have hZe : symmetricCoordinates (fun ij => coordinates ((X, Z), y) (Sum.inl (Sum.inr ij))) =
      (Z : Mat 4 ℝ) := symmetricCoordinates_entries _ (sym_transpose Z)
  have hXpsd : (X : Mat 4 ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.property fun a => ?_
    have h1 := top_nonneg lam h a
    rw [hlam] at h1
    simp only [topL, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [hXe] at h1
    simpa using h1
  have hcert : ∀ (u : Fin 4 → ℝ) (D : Mat 4 ℝ), Dᵀ = D → ∀ z : Fin 3 → ℝ,
      (z 0 ≠ 0 ∨ z 1 ≠ 0) → 0 ≤ certFun u D z (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y := by
    intro u D hD z hz
    have h1 := certificate lam h u D hD z hz
    rw [hlam] at h1
    simp only [certL, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [hXe, hZe] at h1
    exact h1
  have hcert' : ∀ (u : Fin 4 → ℝ) (D : Mat 4 ℝ), Dᵀ = D →
      0 ≤ certFun u D y (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y := by
    intro u D hD
    by_cases hy : y 0 ≠ 0 ∨ y 1 ≠ 0
    · exact hcert u D hD y hy
    · push Not at hy
      have hf : Continuous fun ε : ℝ => ![ε, y 1, y 2] := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · show Continuous fun ε : ℝ => ε
          exact continuous_id
        · show Continuous fun _ : ℝ => y 1
          exact continuous_const
        · show Continuous fun _ : ℝ => y 2
          exact continuous_const
      have hcont := certFun_continuous u D (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y _ hf
      have hclosed : IsClosed {ε : ℝ | 0 ≤ certFun u D ![ε, y 1, y 2] (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y} :=
        isClosed_le continuous_const hcont
      have hsub : ({0}ᶜ : Set ℝ) ⊆
          {ε : ℝ | 0 ≤ certFun u D ![ε, y 1, y 2] (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y} := by
        intro ε hε
        exact hcert u D hD _ (Or.inl hε)
      have h0 : (0 : ℝ) ∈ {ε : ℝ | 0 ≤ certFun u D ![ε, y 1, y 2] (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y} :=
        closure_minimal hsub hclosed (dense_compl_singleton (0 : ℝ) 0)
      have hy' : y = ![0, y 1, y 2] := by
        ext i
        fin_cases i
        · exact hy.1
        · rfl
        · rfl
      have e : certFun u D y (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y =
          certFun u D ![0, y 1, y 2] (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y :=
        congrArg (fun z => certFun u D z (X : Mat 4 ℝ) (Z : Mat 4 ℝ) y) hy'
      rw [e]
      exact h0
  have hB : ∀ (u : Fin 4 → ℝ) (D : Mat 4 ℝ), Dᵀ = D →
      0 ≤ Matrix.trace ((D * ((jMat u)ᵀ * G))ᵀ * (X : Mat 4 ℝ) * (D * ((jMat u)ᵀ * G))) -
        2 * Matrix.trace ((D * ((jMat u)ᵀ * G))ᵀ * ((jMat u)ᵀ * G)) + u ⬝ᵥ (Z : Mat 4 ℝ) *ᵥ u := by
    intro u D hD
    have hc := hcert' u D hD
    unfold certFun at hc
    rw [qPol_self, ← hG] at hc
    have e1 : Matrix.trace (jMat u * D * (X : Mat 4 ℝ) * D * (jMat u)ᵀ * (G * Gᵀ)) =
        Matrix.trace ((D * ((jMat u)ᵀ * G))ᵀ * (X : Mat 4 ℝ) * (D * ((jMat u)ᵀ * G))) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
        ← Matrix.mul_assoc (jMat u * D * (X : Mat 4 ℝ) * D * (jMat u)ᵀ) G Gᵀ,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e2 : Matrix.trace (jMat u * D * (jMat u)ᵀ * (G * Gᵀ)) =
        Matrix.trace ((D * ((jMat u)ᵀ * G))ᵀ * ((jMat u)ᵀ * G)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
        ← Matrix.mul_assoc (jMat u * D * (jMat u)ᵀ) G Gᵀ, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, e2] at hc
    linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (pencil_isHermitian _ _ (sym_transpose X) (sym_transpose Z) G) fun v => ?_
  have hv : v = Sum.elim (fun p : Fin 4 × Fin 4 =>
      (Matrix.of fun i j : Fin 4 => v (Sum.inl (i, j))) p.1 p.2) (fun i => v (Sum.inr i)) := by
    funext i
    rcases i with ⟨i, j⟩ | i <;> rfl
  have hs : star v = v := by
    ext i
    simp
  rw [hs, hv, pencil_quadform]
  exact la_core (X : Mat 4 ℝ) hXpsd _ _ (fun D hD => hB _ D hD) _

end

end F095
