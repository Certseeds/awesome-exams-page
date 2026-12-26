module

public import awesome_exams.ma103.midterm.y2024_spring.p1_5.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_5

open scoped Matrix

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  intro h
  have hAB := h !![0, 1; 1, 0] !![1, 0; 0, 2] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h01 := congrFun (congrFun hAB 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h01

end

end awesome_exams.ma103.midterm.y2024_spring.p1_5
