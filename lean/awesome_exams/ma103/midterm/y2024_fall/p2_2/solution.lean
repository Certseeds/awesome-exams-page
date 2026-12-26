module

public import awesome_exams.ma103.midterm.y2024_fall.p2_2.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_2

open scoped Matrix

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matA, matL, matD, matU, Matrix.mul_apply, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [matL]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [matL]
  · intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [matU]
  · intro i; fin_cases i <;> norm_num [matU]
  · intro i j hne; fin_cases i <;> fin_cases j <;> simp_all [matD]

end

end awesome_exams.ma103.midterm.y2024_fall.p2_2
