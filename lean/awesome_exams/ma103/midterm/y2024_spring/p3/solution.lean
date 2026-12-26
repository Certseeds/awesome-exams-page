module

public import awesome_exams.ma103.midterm.y2024_spring.p3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p3

@[expose] public section

theorem p3 : p3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matL, matU, matA, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [matL]
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [matU] at *
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [matL] at *

end

end awesome_exams.ma103.midterm.y2024_spring.p3
