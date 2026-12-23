import Mathlib

/-! A real symmetric matrix is positive semidefinite iff every complex root of its
characteristic polynomial is a nonnegative real number. -/

namespace F095

open Matrix Polynomial

theorem aeval_charpoly_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) (t : ℂ) :
    Polynomial.aeval t M.charpoly = 0 ↔ ∃ i, t = (hM.eigenvalues i : ℂ) := by
  rw [hM.charpoly_eq]
  simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, sub_eq_zero]
  rfl

theorem posSemidef_iff_charpoly_roots {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) :
    M.PosSemidef ↔ ∀ t : ℂ, Polynomial.aeval t M.charpoly = 0 → t.im = 0 ∧ 0 ≤ t.re := by
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h t ht
    obtain ⟨i, rfl⟩ := (aeval_charpoly_eq_zero_iff M hM t).1 ht
    exact ⟨by simp, by simpa using h i⟩
  · intro h i
    have := (h (hM.eigenvalues i : ℂ) ((aeval_charpoly_eq_zero_iff M hM _).2 ⟨i, rfl⟩)).2
    simpa using this
