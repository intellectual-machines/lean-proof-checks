import F095.Gram
import F095.MatchingCert

/-!
The degree-two matching identity (Lemma `lem:matching` of the paper).

Instead of the paper's analytic argument (value and derivative at `α`), the identity is
verified algebraically: with `C(θ) = R₀ M(θ)` as in the paper, the difference of the two sides
of the pairing identity is an explicit combination of the four real equations
`(1 - p) g = \bar h β`, `p h = \bar g β` defining the rotation and of the circle relations.
The polynomial certificates below were produced by computer algebra and are checked by `ring`.
-/

namespace F095

noncomputable section

open Matrix

/-- Right multiplication by a unit quaternion, in the real coordinates used for `gram`. -/
def rotM (a1 a2 e1 e2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a1, -e1, -e2, a2;
     e1, a1, a2, e2;
     e2, -a2, a1, -e1;
     -a2, -e2, e1, a1]

theorem rotM_mul_transpose (a1 a2 e1 e2 : ℝ) :
    rotM a1 a2 e1 e2 * (rotM a1 a2 e1 e2)ᵀ = (a1 ^ 2 + a2 ^ 2 + e1 ^ 2 + e2 ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

/-- The rotation `M(θ)` of the paper as a function of `x = cos 2θ`, `y = sin 2θ`. -/
def rotK (c0 s0 p b1 b2 x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rotM (p + (1 - p) * ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y))
    ((1 - p) * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y))
    (b1 * (1 - ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y)) +
      b2 * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y))
    (b2 * (1 - ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y)) -
      b1 * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y))

theorem rotK_affine (c0 s0 p b1 b2 x y : ℝ) :
    rotK c0 s0 p b1 b2 x y = rotK c0 s0 p b1 b2 0 0 +
      x • (rotK c0 s0 p b1 b2 1 0 - rotK c0 s0 p b1 b2 0 0) +
      y • (rotK c0 s0 p b1 b2 0 1 - rotK c0 s0 p b1 b2 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotK, rotM] <;> ring

theorem rotK_mul_transpose (c0 s0 p b1 b2 x y : ℝ) (h0 : c0 ^ 2 + s0 ^ 2 = 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hp : p * (1 - p) = b1 ^ 2 + b2 ^ 2) :
    rotK c0 s0 p b1 b2 x y * (rotK c0 s0 p b1 b2 x y)ᵀ = 1 := by
  rw [rotK, rotM_mul_transpose]
  have hA : (c0 ^ 2 - s0 ^ 2) ^ 2 + (2 * c0 * s0) ^ 2 = 1 := by
    linear_combination (c0 ^ 2 + s0 ^ 2 + 1) * h0
  have hK : ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y) ^ 2 +
      ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y) ^ 2 = 1 := by
    linear_combination (x ^ 2 + y ^ 2) * hA + hxy
  have hn : (p + (1 - p) * ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y)) ^ 2 +
      ((1 - p) * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y)) ^ 2 +
      (b1 * (1 - ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y)) +
        b2 * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y)) ^ 2 +
      (b2 * (1 - ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y)) -
        b1 * ((2 * c0 * s0) * x - (c0 ^ 2 - s0 ^ 2) * y)) ^ 2 = 1 := by
    linear_combination ((1 - p) ^ 2 + (b1 ^ 2 + b2 ^ 2)) * hK +
      (-(2 - 2 * ((c0 ^ 2 - s0 ^ 2) * x + (2 * c0 * s0) * y))) * hp
  rw [hn, one_smul]

/-- Existence of the rotation parameters `p = |g|²/δ`, `β = g h/δ` (or `p = 1`, `β = 0` when
`δ = 0`). -/
theorem rot_exists (g1 g2 h1 h2 : ℝ) : ∃ p b1 b2 : ℝ,
    (1 - p) * g1 = h1 * b1 + h2 * b2 ∧ (1 - p) * g2 = h1 * b2 - h2 * b1 ∧
    p * h1 = g1 * b1 + g2 * b2 ∧ p * h2 = g1 * b2 - g2 * b1 ∧
    p * (1 - p) = b1 ^ 2 + b2 ^ 2 := by
  by_cases hδ : g1 ^ 2 + g2 ^ 2 + h1 ^ 2 + h2 ^ 2 = 0
  · have e1 : g1 = 0 := by nlinarith [sq_nonneg g1, sq_nonneg g2, sq_nonneg h1, sq_nonneg h2]
    have e2 : g2 = 0 := by nlinarith [sq_nonneg g1, sq_nonneg g2, sq_nonneg h1, sq_nonneg h2]
    have e3 : h1 = 0 := by nlinarith [sq_nonneg g1, sq_nonneg g2, sq_nonneg h1, sq_nonneg h2]
    have e4 : h2 = 0 := by nlinarith [sq_nonneg g1, sq_nonneg g2, sq_nonneg h1, sq_nonneg h2]
    exact ⟨1, 0, 0, by simp [e1, e2, e3, e4]⟩
  · refine ⟨(g1 ^ 2 + g2 ^ 2) / (g1 ^ 2 + g2 ^ 2 + h1 ^ 2 + h2 ^ 2),
      (g1 * h1 - g2 * h2) / (g1 ^ 2 + g2 ^ 2 + h1 ^ 2 + h2 ^ 2),
      (g1 * h2 + g2 * h1) / (g1 ^ 2 + g2 ^ 2 + h1 ^ 2 + h2 ^ 2), ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp
      ring

/-- The pairing identity for an explicit symmetric matrix and explicit rotation parameters. -/
theorem pairing_core (S11 S12 S13 S22 S23 S33 c0 s0 τ ρ p b1 b2 c s η ξ : ℝ)
    (h0 : c0 ^ 2 + s0 ^ 2 = 1) (h : c ^ 2 + s ^ 2 = 1) (hτ : τ ≠ 0)
    (hk1 : (1 - p) * (-S13*c0*τ + S22*ρ - 2*S23*c0^2*s0*τ + S23*s0*τ*(c0^2 - s0^2) + S33*ρ) = (S12*s0*τ - 2*S22*c0*s0^2*τ + S33*c0*τ*(c0^2 - s0^2)) * b1 + (S12*c0*τ - S22*s0*τ*(c0^2 - s0^2) - 2*S33*c0^2*s0*τ) * b2)
    (hk2 : (1 - p) * (S13*s0*τ - 2*S23*c0*s0^2*τ - S23*c0*τ*(c0^2 - s0^2)) = (S12*s0*τ - 2*S22*c0*s0^2*τ + S33*c0*τ*(c0^2 - s0^2)) * b2 - (S12*c0*τ - S22*s0*τ*(c0^2 - s0^2) - 2*S33*c0^2*s0*τ) * b1)
    (hk3 : p * (S12*s0*τ - 2*S22*c0*s0^2*τ + S33*c0*τ*(c0^2 - s0^2)) = (-S13*c0*τ + S22*ρ - 2*S23*c0^2*s0*τ + S23*s0*τ*(c0^2 - s0^2) + S33*ρ) * b1 + (S13*s0*τ - 2*S23*c0*s0^2*τ - S23*c0*τ*(c0^2 - s0^2)) * b2)
    (hk4 : p * (S12*c0*τ - S22*s0*τ*(c0^2 - s0^2) - 2*S33*c0^2*s0*τ) = (-S13*c0*τ + S22*ρ - 2*S23*c0^2*s0*τ + S23*s0*τ*(c0^2 - s0^2) + S33*ρ) * b2 - (S13*s0*τ - 2*S23*c0*s0^2*τ - S23*c0*τ*(c0^2 - s0^2)) * b1) :
    ∑ i, ∑ j, (!![S11, S12, S13; S12, S22, S23; S13, S23, S33] * gram c s η ξ) i j *
        (gram c0 s0 τ ρ * rotK c0 s0 p b1 b2 (c ^ 2 - s ^ 2) (2 * c * s)) i j =
      Matrix.trace (!![S11, S12, S13; S12, S22, S23; S13, S23, S33] *
        qPol ![η * c, η * s, ξ] ![τ * c0, τ * s0, ρ]) := by
  have key : ∀ d : ℝ, d = (∑ i, ∑ j,
      (!![S11, S12, S13; S12, S22, S23; S13, S23, S33] * gram c s η ξ) i j *
        (gram c0 s0 τ ρ * rotK c0 s0 p b1 b2 (c ^ 2 - s ^ 2) (2 * c * s)) i j) -
      Matrix.trace (!![S11, S12, S13; S12, S22, S23; S13, S23, S33] *
        qPol ![η * c, η * s, ξ] ![τ * c0, τ * s0, ρ]) → τ * d = 0 := by
    intro d hd
    simp [Fin.sum_univ_three, Fin.sum_univ_four, Matrix.mul_apply, gram, gramU, gramV, rotK,
      rotM, qPol, qMatrix, Matrix.trace, Matrix.vecMul, dotProduct] at hd
    refine pairing_cert S11 S12 S13 S22 S23 S33 c0 s0 τ ρ p b1 b2 c s η ξ d h0 h
      hk1 hk2 hk3 hk4 ?_
    linear_combination hd
  rcases mul_eq_zero.mp (key _ rfl) with h1 | h1
  · exact absurd h1 hτ
  · exact sub_eq_zero.mp h1

/-- Degree-two matching (Lemma `lem:matching`): the matrix `C(θ) = C0 + cos 2θ • C1 + sin 2θ • C2`
has constant Gram matrix `Q(z)` and its `S`-pairing with the Gram factor on the slice at angle
`θ` is `tr(S Q(Y_θ(η, ξ), z))`. -/
theorem matching (S : Mat 3 ℝ) (hS : Sᵀ = S) (z : Fin 3 → ℝ) (hz : z 0 ≠ 0 ∨ z 1 ≠ 0) :
    ∃ C0 C1 C2 : Matrix (Fin 3) (Fin 4) ℝ, ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      (C0 + (c ^ 2 - s ^ 2) • C1 + (2 * c * s) • C2) *
        (C0 + (c ^ 2 - s ^ 2) • C1 + (2 * c * s) • C2)ᵀ = qMatrix z ∧
      ∀ η ξ : ℝ, ∑ i, ∑ j, (S * gram c s η ξ) i j *
        (C0 + (c ^ 2 - s ^ 2) • C1 + (2 * c * s) • C2) i j =
          Matrix.trace (S * qPol ![η * c, η * s, ξ] z) := by
  obtain ⟨α, τ, h1, h2⟩ := exists_polar (z 0) (z 1)
  have hτ : τ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h1 h2
    rcases hz with h | h
    · exact h h1
    · exact h h2
  have h0 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hzv : z = ![τ * Real.cos α, τ * Real.sin α, z 2] := by
    ext i
    fin_cases i
    · exact h1
    · exact h2
    · rfl
  have e10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have e20 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have e21 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  have hSv : S = !![S 0 0, S 0 1, S 0 2; S 0 1, S 1 1, S 1 2; S 0 2, S 1 2, S 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e10, e20, e21]
  obtain ⟨p, b1, b2, hk1, hk2, hk3, hk4, hp⟩ := rot_exists
    (-S 0 2*Real.cos α*τ + S 1 1*z 2 - 2*S 1 2*Real.cos α^2*Real.sin α*τ + S 1 2*Real.sin α*τ*(Real.cos α^2 - Real.sin α^2) + S 2 2*z 2)
    (S 0 2*Real.sin α*τ - 2*S 1 2*Real.cos α*Real.sin α^2*τ - S 1 2*Real.cos α*τ*(Real.cos α^2 - Real.sin α^2))
    (S 0 1*Real.sin α*τ - 2*S 1 1*Real.cos α*Real.sin α^2*τ + S 2 2*Real.cos α*τ*(Real.cos α^2 - Real.sin α^2))
    (S 0 1*Real.cos α*τ - S 1 1*Real.sin α*τ*(Real.cos α^2 - Real.sin α^2) - 2*S 2 2*Real.cos α^2*Real.sin α*τ)
  refine ⟨gram (Real.cos α) (Real.sin α) τ (z 2) * rotK (Real.cos α) (Real.sin α) p b1 b2 0 0,
    gram (Real.cos α) (Real.sin α) τ (z 2) * (rotK (Real.cos α) (Real.sin α) p b1 b2 1 0 -
      rotK (Real.cos α) (Real.sin α) p b1 b2 0 0),
    gram (Real.cos α) (Real.sin α) τ (z 2) * (rotK (Real.cos α) (Real.sin α) p b1 b2 0 1 -
      rotK (Real.cos α) (Real.sin α) p b1 b2 0 0), ?_⟩
  intro c s h
  have hC : gram (Real.cos α) (Real.sin α) τ (z 2) * rotK (Real.cos α) (Real.sin α) p b1 b2 0 0 +
      (c ^ 2 - s ^ 2) • (gram (Real.cos α) (Real.sin α) τ (z 2) *
        (rotK (Real.cos α) (Real.sin α) p b1 b2 1 0 -
          rotK (Real.cos α) (Real.sin α) p b1 b2 0 0)) +
      (2 * c * s) • (gram (Real.cos α) (Real.sin α) τ (z 2) *
        (rotK (Real.cos α) (Real.sin α) p b1 b2 0 1 -
          rotK (Real.cos α) (Real.sin α) p b1 b2 0 0)) =
      gram (Real.cos α) (Real.sin α) τ (z 2) *
        rotK (Real.cos α) (Real.sin α) p b1 b2 (c ^ 2 - s ^ 2) (2 * c * s) := by
    rw [rotK_affine (Real.cos α) (Real.sin α) p b1 b2 (c ^ 2 - s ^ 2) (2 * c * s)]
    simp only [Matrix.mul_add, Matrix.mul_smul]
  have hxy : (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = 1 := by
    linear_combination (c ^ 2 + s ^ 2 + 1) * h
  rw [hC]
  constructor
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (gram (Real.cos α) (Real.sin α) τ (z 2)),
      rotK_mul_transpose _ _ _ _ _ _ _ h0 hxy hp, Matrix.mul_one,
      gram_mul_transpose _ _ _ _ h0, ← hzv]
  · intro η ξ
    have key := pairing_core (S 0 0) (S 0 1) (S 0 2) (S 1 1) (S 1 2) (S 2 2)
      (Real.cos α) (Real.sin α) τ (z 2) p b1 b2 c s η ξ h0 h hτ hk1 hk2 hk3 hk4
    rw [← hSv, ← hzv] at key
    exact key

end

end F095
