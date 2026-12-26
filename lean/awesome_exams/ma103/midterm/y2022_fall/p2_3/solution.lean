module

public import awesome_exams.ma103.midterm.y2022_fall.p2_3.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_3

open scoped Matrix

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  intro lam
  constructor
  · rintro ⟨B, hB, hAB⟩
    by_contra hlam
    have hdet : (matA lam).det = 5 * (lam - 1) := by
      simp [matA, Matrix.det_fin_three]
      ring
    have hdet0 : (matA lam).det ≠ 0 := by
      rw [hdet]
      intro h
      apply hlam
      linarith
    have hunit : IsUnit (matA lam).det := isUnit_iff_ne_zero.mpr hdet0
    have h1 : (matA lam)⁻¹ * (matA lam) = 1 :=
      Matrix.nonsing_inv_mul _ hunit
    have : B = 0 := by
      calc B = 1 * B := (one_mul B).symm
        _ = ((matA lam)⁻¹ * matA lam) * B := by rw [h1]
        _ = (matA lam)⁻¹ * (matA lam * B) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hAB, Matrix.mul_zero]
    exact hB this
  · intro hlam
    subst hlam
    refine ⟨!![0, 0, 0; 1, 1, 1; 1, 1, 1], ?_, ?_⟩
    · intro hzero
      have h10 := congrFun (congrFun hzero 1) 0
      norm_num at h10
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matA, Matrix.mul_apply, Fin.sum_univ_three]

end

end awesome_exams.ma103.midterm.y2022_fall.p2_3
