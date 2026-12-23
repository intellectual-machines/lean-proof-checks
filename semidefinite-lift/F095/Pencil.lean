import F095.Upstream
import F095.Spectral

/-!
The slice pencil and the slice lemma (Lemma `lem:slice` of the paper), in the following
form: for *any* real `3 × 4` Gram factor `G` of `Q(y)`, the point `(X, Z, y)` lies in the cone
iff the `20 × 20` symmetric pencil `[[I₄ ⊗ X, 𝓑(G)], [𝓑(G)ᵀ, Z]]` is positive semidefinite.
-/

namespace F095

noncomputable section

open Matrix Polynomial

universe u

/-- Index type of the `20 × 20` slice pencil: four top blocks of size four, one bottom block. -/
abbrev Idx20 := (Fin 4 × Fin 4) ⊕ Fin 4

/-- The matrix `B(r) = [[0, rᵀ], [-r, 0]]` of equation (BJ). -/
def bMat {R : Type u} [CommRing R] (r : Fin 3 → R) : Mat 4 R :=
  fun i j => Fin.cases (Fin.cases 0 (fun j' => r j') j)
    (fun i' => Fin.cases (-(r i')) (fun _ => 0) j) i

/-- The stacked matrix `𝓑`, with rows indexed by (row within block, block). -/
def bStack {R : Type u} [CommRing R] (G : Matrix (Fin 3) (Fin 4) R) :
    Matrix (Fin 4 × Fin 4) (Fin 4) R :=
  fun p k => bMat (fun a => G a p.2) p.1 k

/-- The slice pencil for a given Gram factor `G`. -/
def pencil {R : Type u} [CommRing R] (X Z : Mat 4 R) (G : Matrix (Fin 3) (Fin 4) R) :
    Matrix Idx20 Idx20 R :=
  Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X) (bStack G) (bStack G)ᵀ Z

/-- `phi` with the matrix `Q(y)` replaced by an arbitrary matrix. -/
def phiQ {R : Type u} [CommRing R] (Q : Mat 3 R) (X : Mat 4 R) : Mat 4 R :=
  fun i j => Fin.cases
    (Fin.cases
      (Matrix.trace (Q * X.submatrix Fin.succ Fin.succ))
      (fun j => -(∑ k, X 0 k.succ * Q k j)) j)
    (fun i => Fin.cases
      (-(∑ k, Q i k * X k.succ 0))
      (fun j => X 0 0 * Q i j) j) i

theorem phi_eq_phiQ {R : Type u} [CommRing R] (y : Fin 3 → R) (X : Mat 4 R) :
    phi y X = phiQ (qMatrix y) X := rfl

/-- Variant of `phiQ` which is what `Σ_j B(r_j)ᵀ W B(r_j)` literally computes. -/
def phiN {R : Type u} [CommRing R] (Q : Mat 3 R) (X : Mat 4 R) : Mat 4 R :=
  fun i j => Fin.cases
    (Fin.cases
      (∑ a, ∑ b, Q a b * X a.succ b.succ)
      (fun j => -(∑ k, X k.succ 0 * Q k j)) j)
    (fun i => Fin.cases
      (-(∑ k, Q i k * X 0 k.succ))
      (fun j => X 0 0 * Q i j) j) i

theorem phiN_eq_phiQ {R : Type u} [CommRing R] (Q : Mat 3 R) (X : Mat 4 R)
    (hX : ∀ a b, X a b = X b a) (_hQ : ∀ a b, Q a b = Q b a) : phiN Q X = phiQ Q X := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [phiN, phiQ, Fin.cases_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.submatrix_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hX b.succ a.succ]
    · simp only [phiN, phiQ, Fin.cases_zero, Fin.cases_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hX k.succ 0]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [phiN, phiQ, Fin.cases_zero, Fin.cases_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hX k.succ 0]
    · simp only [phiN, phiQ, Fin.cases_succ]

/-- Equation (Phi-factor): `Σ_j B(r_j)ᵀ W B(r_j) = Φ(W)` with `Q = G Gᵀ`. -/
theorem bStack_mul_mul {R : Type u} [CommRing R] (G : Matrix (Fin 3) (Fin 4) R) (W : Mat 4 R) :
    (bStack G)ᵀ * (Matrix.blockDiagonal fun _ : Fin 4 => W) * bStack G = phiN (G * Gᵀ) W := by
  ext i k
  have h : ((bStack G)ᵀ * (Matrix.blockDiagonal fun _ : Fin 4 => W) * bStack G) i k =
      ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        bMat (fun x => G x j) a i * W a b * bMat (fun x => G x j) b k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.blockDiagonal_apply,
      Fintype.sum_prod_type, bStack, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_comm, mul_left_comm] <;> ring
  rw [h]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [bMat, phiN, Matrix.mul_apply, Fin.sum_univ_succ]
      ring
    · simp [bMat, phiN, Matrix.mul_apply, Fin.sum_univ_succ]
      ring
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [bMat, phiN, Matrix.mul_apply, Fin.sum_univ_succ]
      ring
    · simp [bMat, phiN, Matrix.mul_apply, Fin.sum_univ_succ]
      ring

theorem det_pencil_mul {R : Type u} [CommRing R] (X Z : Mat 4 R)
    (P : Matrix (Fin 4 × Fin 4) (Fin 4) R) (P' : Matrix (Fin 4) (Fin 4 × Fin 4) R) :
    (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X) P P' Z).det * X.det ^ 16 =
      X.det ^ 16 *
        (X.det • Z - P' * (Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate) * P).det := by
  have hAA' : (Matrix.blockDiagonal fun _ : Fin 4 => X) *
      (Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate) =
        X.det • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R) := by
    rw [← Matrix.blockDiagonal_mul]
    simp only [Matrix.mul_adjugate]
    rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_smul]
    rfl
  have hN : (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate)
      (-((Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate) * P)) 0
      (X.det • (1 : Mat 4 R))).det = X.det ^ 16 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal, Matrix.det_smul]
    simp only [Matrix.det_adjugate, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Matrix.det_one, mul_one]
    ring
  have hMN : Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X) P P' Z *
      Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate)
        (-((Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate) * P)) 0
        (X.det • (1 : Mat 4 R)) =
      Matrix.fromBlocks (X.det • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R)) 0
        (P' * Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate)
        (X.det • Z - P' * (Matrix.blockDiagonal fun _ : Fin 4 => X.adjugate) * P) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp [hAA']
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, hAA']
      simp
    · simp
    · simp [Matrix.mul_assoc, sub_eq_neg_add]
  rw [← hN, ← Matrix.det_mul, hMN, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, hN]
  simp [Fintype.card_prod]

theorem bMat_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin 3 → R) :
    (bMat r).map f = bMat (fun a => f (r a)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp [bMat]

theorem bStack_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (G : Matrix (Fin 3) (Fin 4) R) : (bStack G).map f = bStack (G.map f) := by
  ext p k
  have := congrFun (congrFun (bMat_map f (fun a => G a p.2)) p.1) k
  simpa [bStack] using this

theorem qMatrix_neg {R : Type u} [CommRing R] (y : Fin 3 → R) :
    qMatrix (fun i => -y i) = qMatrix y := by
  ext i j
  by_cases h : i = j <;> simp [qMatrix, h]

theorem qMatrix_symm {R : Type u} [CommRing R] (y : Fin 3 → R) (a b : Fin 3) :
    qMatrix y a b = qMatrix y b a := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : ¬ b = a := fun e => h e.symm
    simp [qMatrix, h, h', mul_comm]

theorem charmatrix_eq (M : Mat 4 ℝ) :
    M.charmatrix = (Polynomial.X : ℝ[X]) • (1 : Mat 4 ℝ[X]) - M.map Polynomial.C := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.charmatrix_apply]
  · simp [Matrix.charmatrix_apply, h]

theorem charmatrix_blockDiagonal' (X : Mat 4 ℝ) :
    (Matrix.blockDiagonal fun _ : Fin 4 => X).charmatrix =
      Matrix.blockDiagonal fun _ : Fin 4 => X.charmatrix := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  by_cases hk : k = k'
  · subst hk
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix_apply]
    · simp [Matrix.charmatrix_apply, h]
  · have hne : (i, k) ≠ (j, k') := fun e => hk (Prod.ext_iff.mp e).2
    simp [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal_apply, hk]

/-- The shape of the characteristic matrix of a pencil, over an arbitrary base change. -/
def pencilChar {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X' Z' : Mat 4 S)
    (G : Matrix (Fin 3) (Fin 4) R) : Matrix Idx20 Idx20 S :=
  Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin 4 => X')
    (-(bStack G).map f) (-((bStack G)ᵀ).map f) Z'

theorem charmatrix_pencil (X Z : Mat 4 ℝ) (G : Matrix (Fin 3) (Fin 4) ℝ) :
    (pencil X Z G).charmatrix =
      pencilChar (Polynomial.C : ℝ →+* ℝ[X]) X.charmatrix Z.charmatrix G := by
  rw [pencil, Matrix.charmatrix_fromBlocks, charmatrix_blockDiagonal']
  rfl

theorem adjugate_charmatrix_symm (X : Mat 4 ℝ) (hX : Xᵀ = X) (a b : Fin 4) :
    X.charmatrix.adjugate a b = X.charmatrix.adjugate b a := by
  have h1 : X.charmatrixᵀ = X.charmatrix := by
    rw [← Matrix.charmatrix_transpose, hX]
  have h2 := Matrix.adjugate_transpose X.charmatrix
  rw [h1] at h2
  exact (congrFun (congrFun h2 a) b).symm

theorem pencil_phi {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : Mat 4 S) (hW : ∀ a b, W a b = W b a)
    (G : Matrix (Fin 3) (Fin 4) R) (y : Fin 3 → R) (hG : G * Gᵀ = qMatrix y) :
    (-((bStack G)ᵀ).map f) * (Matrix.blockDiagonal fun _ : Fin 4 => W) * (-(bStack G).map f) =
      phi (fun i => -f (y i)) W := by
  have e1 : (-((bStack G)ᵀ).map f) * (Matrix.blockDiagonal fun _ : Fin 4 => W) *
      (-(bStack G).map f) =
      (bStack (G.map f))ᵀ * (Matrix.blockDiagonal fun _ : Fin 4 => W) * bStack (G.map f) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.transpose_map,
      bStack_map]
  have e2 : qMatrix (fun i => -f (y i)) = G.map f * (G.map f)ᵀ := by
    rw [qMatrix_neg (fun i => f (y i)), ← qMatrix_map, ← hG, Matrix.map_mul,
      Matrix.transpose_map]
  rw [e1, bStack_mul_mul, phi_eq_phiQ, e2]
  apply phiN_eq_phiQ _ _ hW
  intro a b
  have : (G.map f * (G.map f)ᵀ)ᵀ = G.map f * (G.map f)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (congrFun (congrFun this a) b).symm

theorem cancel16 {R : Type} [CommRing R] [IsDomain R] {a b c : R} (h : a ≠ 0)
    (h2 : b * a ^ 16 = a ^ 16 * c) : b = c :=
  mul_left_cancel₀ (pow_ne_zero 16 h) ((mul_comm _ _).trans h2)

theorem det_pencilChar {R S : Type} [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S)
    (X' Z' : Mat 4 S) (hW : ∀ a b, X'.adjugate a b = X'.adjugate b a) (hd : X'.det ≠ 0)
    (G : Matrix (Fin 3) (Fin 4) R) (y : Fin 3 → R) (hG : G * Gᵀ = qMatrix y) :
    (pencilChar f X' Z' G).det = matrixValue X' Z' (fun i => -f (y i)) := by
  have key := det_pencil_mul X' Z' (-(bStack G).map f) (-((bStack G)ᵀ).map f)
  rw [pencil_phi f X'.adjugate hW G y hG] at key
  exact cancel16 hd key

theorem det_charmatrix_pencil (X Z : Mat 4 ℝ) (hX : Xᵀ = X) (G : Matrix (Fin 3) (Fin 4) ℝ)
    (y : Fin 3 → ℝ) (hG : G * Gᵀ = qMatrix y) :
    (pencil X Z G).charmatrix.det = matrixValue X.charmatrix Z.charmatrix
      (fun i => -Polynomial.C (y i)) := by
  rw [charmatrix_pencil]
  exact det_pencilChar (Polynomial.C : ℝ →+* ℝ[X]) X.charmatrix Z.charmatrix
    (adjugate_charmatrix_symm X hX) (Matrix.charpoly_monic X).ne_zero G y hG

/-- The characteristic polynomial of the slice pencil is the line polynomial. -/
theorem charpoly_pencil (X Z : Mat 4 ℝ) (hX : Xᵀ = X) (G : Matrix (Fin 3) (Fin 4) ℝ)
    (y : Fin 3 → ℝ) (hG : G * Gᵀ = qMatrix y) :
    (pencil X Z G).charpoly = matrixValue
      ((Polynomial.X : ℝ[X]) • (1 : Mat 4 ℝ[X]) - X.map Polynomial.C)
      ((Polynomial.X : ℝ[X]) • (1 : Mat 4 ℝ[X]) - Z.map Polynomial.C)
      (fun i => -Polynomial.C (y i)) := by
  rw [← charmatrix_eq, ← charmatrix_eq, ← det_charmatrix_pencil X Z hX G y hG]
  rfl

theorem pencil_isHermitian (X Z : Mat 4 ℝ) (hX : Xᵀ = X) (hZ : Zᵀ = Z)
    (G : Matrix (Fin 3) (Fin 4) ℝ) : (pencil X Z G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, pencil,
    Matrix.fromBlocks_transpose, Matrix.blockDiagonal_transpose, Matrix.transpose_transpose,
    hX, hZ]

theorem sym_transpose (X : Sym 4) : (X : Mat 4 ℝ)ᵀ = (X : Mat 4 ℝ) := by
  have h : (X : Mat 4 ℝ).IsHermitian := X.property
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h.eq

/-- Slice lemma: membership in the cone is positive semidefiniteness of the slice pencil,
for any Gram factor `G` of `Q(y)`. -/
theorem mem_cone_iff (X Z : Sym 4) (y : Fin 3 → ℝ) (G : Matrix (Fin 3) (Fin 4) ℝ)
    (hG : G * Gᵀ = qMatrix y) :
    ((X, Z), y) ∈ cone ↔ (pencil (X : Mat 4 ℝ) (Z : Mat 4 ℝ) G).PosSemidef := by
  rw [posSemidef_iff_charpoly_roots _
      (pencil_isHermitian _ _ (sym_transpose X) (sym_transpose Z) G),
    charpoly_pencil _ _ (sym_transpose X) G y hG, ← linePolynomial_eq]
  rfl

end

end F095
