module

public import awesome_exams.ma103.midterm.y2023_fall.p5.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p5

@[expose] public section

theorem p5_1 : p5_1_stmt := by
  intro X Y c
  funext i
  fin_cases i <;>
    simp [Tvec, matA, matB, matC, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]
  ring

theorem p5_2 : p5_2_stmt := by
  intro j
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [Tvec, matA, matB, matC, vs, v1, v2, v3, v4, Mrep, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem p5_3 : p5_3_stmt := by
  funext i
  fin_cases i <;>
    norm_num [Tvec, X0, matA, matB, matC, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]

end

end awesome_exams.ma103.midterm.y2023_fall.p5
