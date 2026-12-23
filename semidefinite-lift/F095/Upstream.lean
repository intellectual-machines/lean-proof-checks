import F095.Defs

/-!
Evaluation lemmas for the defining polynomial.

The statements and proofs in this file are adapted from the openai/math repository
(`OAI/Analysis/HyperbolicCones/PolynomialEvaluation.lean` and `LineEvaluation.lean`,
Apache License 2.0), restated for the copies of the definitions in `F095.Defs`.
-/

namespace F095

noncomputable section

open Matrix Polynomial MvPolynomial

universe u v

theorem qMatrix_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (y : Fin 3 → R) :
    (qMatrix y).map f = qMatrix (fun i => f (y i)) := by
  ext i j
  by_cases h : i = j <;> simp [qMatrix, h]

theorem phi_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (y : Fin 3 → R) (X : Mat 4 R) :
    (phi y X).map f = phi (fun i => f (y i)) (X.map f) := by
  ext i j
  have hq (a b : Fin 3) : f (qMatrix y a b) = qMatrix (fun k => f (y k)) a b :=
    congrFun (congrFun (qMatrix_map f y) a) b
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [phi, Matrix.trace, Matrix.diag, Matrix.mul_apply, hq]
    · simp [phi, hq]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [phi, hq]
    · simp [phi, hq]

theorem matrixValue_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (X Z : Mat 4 R) (y : Fin 3 → R) :
    f (matrixValue X Z y) = matrixValue (X.map f) (Z.map f) (fun i => f (y i)) := by
  unfold matrixValue
  rw [f.map_det]
  congr 1
  have hp := phi_map f y X.adjugate
  have ha : X.adjugate.map f = (X.map f).adjugate := f.map_adjugate X
  rw [ha] at hp
  ext i j
  have hp' := congrFun (congrFun hp i) j
  simpa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, f.map_det] using
    congrArg (fun z => f X.det * f (Z i j) - z) hp'

theorem symmetricCoordinates_map {R : Type u} {S : Type v} (f : R → S) (v : SymIndex → R) :
    (symmetricCoordinates v).map f = symmetricCoordinates (fun i => f (v i)) := by
  ext i j
  by_cases h : i ≤ j <;> simp [symmetricCoordinates, h]

theorem polynomial_eval₂ {K : Type u} [CommRing K] (f : ℝ →+* K) (v : Coord → K) :
    MvPolynomial.eval₂ f v polynomial = matrixValue
      (symmetricCoordinates fun ij => v (Sum.inl (Sum.inl ij)))
      (symmetricCoordinates fun ij => v (Sum.inl (Sum.inr ij)))
      (fun i => v (Sum.inr i)) := by
  change (MvPolynomial.eval₂Hom f v) (matrixValue _ _ _) = _
  rw [matrixValue_map, symmetricCoordinates_map, symmetricCoordinates_map]
  simp

theorem symmetricCoordinates_affine {K : Type u} [CommRing K]
    (f : ℝ →+* K) (X : Sym 4) (t : K) :
    symmetricCoordinates (fun ij => f ((1 : Mat 4 ℝ) ij.val.1 ij.val.2) * t -
      f ((X : Mat 4 ℝ) ij.val.1 ij.val.2)) =
        t • (1 : Mat 4 K) - (X : Mat 4 ℝ).map f := by
  classical
  ext i j
  have hX : (X : Mat 4 ℝ).IsHermitian := X.property
  have hsym : (X : Mat 4 ℝ) j i = (X : Mat 4 ℝ) i j := by
    simpa using hX.apply i j
  by_cases h : i ≤ j
  · simp [symmetricCoordinates, h, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm]
  · simp [symmetricCoordinates, h, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      eq_comm, hsym, mul_comm]

theorem linePolynomial_eval₂ {K : Type u} [CommRing K]
    (f : ℝ →+* K) (X Z : Sym 4) (y : Fin 3 → ℝ) (t : K) :
    (linePolynomial ((X, Z), y)).eval₂ f t = matrixValue
      (t • (1 : Mat 4 K) - (X : Mat 4 ℝ).map f)
      (t • (1 : Mat 4 K) - (Z : Mat 4 ℝ).map f)
      (fun i => -f (y i)) := by
  let g := Polynomial.eval₂RingHom f t
  have hg : g.comp Polynomial.C = f := by
    ext a
    simp [g]
  change g ((MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (coordinates basePoint i) * Polynomial.X -
      Polynomial.C (coordinates ((X, Z), y) i))) polynomial) = _
  rw [MvPolynomial.map_eval₂Hom, hg]
  change MvPolynomial.eval₂ f _ polynomial = _
  rw [polynomial_eval₂]
  simp only [g, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  change matrixValue
    (symmetricCoordinates (fun ij => f ((1 : Mat 4 ℝ) ij.val.1 ij.val.2) * t -
      f ((X : Mat 4 ℝ) ij.val.1 ij.val.2)))
    (symmetricCoordinates (fun ij => f ((1 : Mat 4 ℝ) ij.val.1 ij.val.2) * t -
      f ((Z : Mat 4 ℝ) ij.val.1 ij.val.2)))
    (fun i => f 0 * t - f (y i)) = _
  rw [symmetricCoordinates_affine, symmetricCoordinates_affine]
  simp

/-- The line polynomial as a determinant over `ℝ[X]`. -/
theorem linePolynomial_eq (X Z : Sym 4) (y : Fin 3 → ℝ) :
    linePolynomial ((X, Z), y) = matrixValue
      ((Polynomial.X : ℝ[X]) • (1 : Mat 4 ℝ[X]) - (X : Mat 4 ℝ).map Polynomial.C)
      ((Polynomial.X : ℝ[X]) • (1 : Mat 4 ℝ[X]) - (Z : Mat 4 ℝ).map Polynomial.C)
      (fun i => -Polynomial.C (y i)) := by
  have h := linePolynomial_eval₂ (Polynomial.C : ℝ →+* ℝ[X]) X Z y Polynomial.X
  rwa [Polynomial.eval₂_C_X] at h

end

end F095
