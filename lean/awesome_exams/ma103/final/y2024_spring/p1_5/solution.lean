module

public import awesome_exams.ma103.final.y2024_spring.p1_5.statement

import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2024_spring.p1_5

open scoped Matrix

public section

private lemma permMat_mul_transpose (σ : Equiv.Perm (Fin 3)) :
    permMat σ * (permMat σ)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, permMat]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij
      simp
    · have hne : σ j ≠ σ i := fun h => hij (σ.injective h).symm
      simp [hij, hne]
  · intro b _ hb
    have hne : σ i ≠ b := fun h => hb h.symm
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ (σ i)) hnot

theorem p1_5 : p1_5_stmt := by
  intro A hA
  rcases hA with ⟨σ, rfl⟩
  have hdet_sq : (permMat σ).det * (permMat σ).det = 1 := by
    have h := congrArg Matrix.det (permMat_mul_transpose σ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  calc
    Matrix.det (-((permMat σ)ᵀ ^ 2024))
        = (-1 : ℝ) ^ 3 * Matrix.det ((permMat σ)ᵀ ^ 2024) := by
            rw [Matrix.det_neg, Fintype.card_fin]
    _ = - Matrix.det ((permMat σ)ᵀ ^ 2024) := by norm_num
    _ = - (Matrix.det (permMat σ)ᵀ) ^ 2024 := by rw [Matrix.det_pow]
    _ = - (Matrix.det (permMat σ)) ^ 2024 := by rw [Matrix.det_transpose]
    _ = -1 := by
      have hdet_pow2 : (Matrix.det (permMat σ)) ^ 2 = 1 := by
        rw [pow_two]
        exact hdet_sq
      have hpow : (Matrix.det (permMat σ)) ^ 2024 = 1 := by
        have h2024 : (2024 : ℕ) = 2 * 1012 := by norm_num
        rw [h2024, pow_mul, hdet_pow2, one_pow]
      simp [hpow]

end

end awesome_exams.ma103.final.y2024_spring.p1_5
