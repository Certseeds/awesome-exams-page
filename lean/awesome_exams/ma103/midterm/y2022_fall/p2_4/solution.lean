module

public import awesome_exams.ma103.midterm.y2022_fall.p2_4.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_4

open scoped Matrix

@[expose] public section

theorem p2_4 : p2_4_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matA, matL, matU, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [matL]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [matU]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [matL]

end

end awesome_exams.ma103.midterm.y2022_fall.p2_4
