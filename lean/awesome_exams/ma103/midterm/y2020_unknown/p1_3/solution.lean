module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_3.statement
import Mathlib.Tactic.Lemma

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_3

open scoped Matrix

public section

private lemma P1_mul_Q : P1 * !![1, 0, 0; -1, 1, 0; 0, 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P1, Matrix.mul_apply, Fin.sum_univ_three]

private lemma P2_mul_P2 : P2 * P2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P2, Matrix.mul_apply, Fin.sum_univ_three]

theorem p1_3 : p1_3_stmt := by
  intro A h
  have hQinv : P1⁻¹ = !![1, 0, 0; -1, 1, 0; 0, 0, 1] := Matrix.inv_eq_right_inv P1_mul_Q
  have hP1inv : P1 * P1⁻¹ = 1 := by
    rw [hQinv]
    exact P1_mul_Q
  have hAP1 : A * P1 = P2 := by
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => P2 * M) h
    simpa [← Matrix.mul_assoc, P2_mul_P2] using hmul
  rw [← hAP1, Matrix.mul_assoc, hP1inv, Matrix.mul_one]

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_3
