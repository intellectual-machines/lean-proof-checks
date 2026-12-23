import F095.Pencil

/-!
Angular Gram factorisation (Lemma `lem:gram` of the paper).

We use the real `3 × 4` factor obtained from the paper's `\widetilde F_θ(η, ξ)` by the fixed
orthogonal change of the four columns
`(Re f₁ + Re f₂)/√2, (Re f₁ - Re f₂)/√2, (Im f₁ + Im f₂)/√2, (Im f₁ - Im f₂)/√2`,
which removes the factor `1/√2`.  Here `c = cos θ`, `s = sin θ`.
-/

namespace F095

noncomputable section

open Matrix

/-- The coefficient of `η` in the Gram factor. -/
def gramU (c s : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-c, 0, 0, s;
     s * (c ^ 2 - s ^ 2), 0, 0, -(s * (2 * c * s));
     0, c * (c ^ 2 - s ^ 2), -(c * (2 * c * s)), 0]

/-- The coefficient of `ξ` in the Gram factor. -/
def gramV : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 1, 0;
     1, 0, 0, 0]

/-- The Gram factor on the slice `y = (η c, η s, ξ)`. -/
def gram (c s η ξ : ℝ) : Matrix (Fin 3) (Fin 4) ℝ := η • gramU c s + ξ • gramV

/-- Angular Gram factorisation. -/
theorem gram_mul_transpose (c s η ξ : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    gram c s η ξ * (gram c s η ξ)ᵀ = qMatrix ![η * c, η * s, ξ] := by
  ext i j
  have key : ∀ d : ℝ,
      d = (gram c s η ξ * (gram c s η ξ)ᵀ) i j - qMatrix ![η * c, η * s, ξ] i j → d = 0 := by
    intro d hd
    fin_cases i <;> fin_cases j <;>
      simp [gram, gramU, gramV, qMatrix, Matrix.mul_apply, Fin.sum_univ_four] at hd <;>
      first
        | linear_combination hd
        | linear_combination hd + (-(c * η ^ 2 * s)) * h
        | linear_combination hd + (η ^ 2 * s ^ 2 * (c ^ 2 + s ^ 2 + 1)) * h
        | linear_combination hd + (-(η * s * ξ)) * h
        | linear_combination hd + (c ^ 2 * η ^ 2 * (c ^ 2 + s ^ 2 + 1)) * h
  exact sub_eq_zero.mp (key _ rfl)

theorem exists_polar (a b : ℝ) : ∃ θ η : ℝ, a = η * Real.cos θ ∧ b = η * Real.sin θ := by
  refine ⟨Complex.arg ⟨a, b⟩, ‖(⟨a, b⟩ : ℂ)‖, ?_, ?_⟩
  · simpa using (Complex.norm_mul_cos_arg ⟨a, b⟩).symm
  · simpa using (Complex.norm_mul_sin_arg ⟨a, b⟩).symm

/-- The polarisation `Q(y, z)` of `Q`. -/
def qPol (y z : Fin 3 → ℝ) : Mat 3 ℝ :=
  (1 / 2 : ℝ) • (qMatrix (y + z) - qMatrix y - qMatrix z)

end

end F095
