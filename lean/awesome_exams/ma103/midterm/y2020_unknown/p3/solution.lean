module

public import awesome_exams.ma103.midterm.y2020_unknown.p3.statement

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p3

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p3 : p3_stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [matA, matL, matU, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i
    fin_cases i <;> norm_num [matL]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [matU]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [matL]

end

end awesome_exams.ma103.midterm.y2020_unknown.p3
