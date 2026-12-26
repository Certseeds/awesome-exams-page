module

public import awesome_exams.ma103.midterm.y2024_spring.p1_1.statement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_1

open scoped Matrix

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro c
  have hmat : (![![2, 3, 1], ![1, -1, 2], ![7, 3, c]] : Fin 3 → (Fin 3 → ℝ)) =
      Matrix.row (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) := by
    rfl
  rw [hmat, Matrix.linearIndependent_row_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, Matrix.det_fin_three]
  have e00 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 2 := rfl
  have e01 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 3 := rfl
  have e02 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 1 := rfl
  have e10 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 1 := rfl
  have e11 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = -1 := rfl
  have e12 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 2 := rfl
  have e20 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 7 := rfl
  have e21 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 3 := rfl
  have e22 : (!![2, 3, 1; 1, -1, 2; 7, 3, c] : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = c := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, not_not]
  constructor
  · intro h
    have h5 : 5 * (8 - c) = 0 := by linarith
    have h8 : (8 - c : ℝ) = 0 := by linarith
    linarith
  · rintro rfl
    ring

end

end awesome_exams.ma103.midterm.y2024_spring.p1_1
