module

public import awesome_exams.ma103.midterm.y2020_unknown.p6.statement

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p6

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p6 : p6_stmt := by
  refine ⟨matA, matB, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matA]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matB]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [matA, matB, Matrix.mul_apply, Fin.sum_univ_two] at h01

end

end awesome_exams.ma103.midterm.y2020_unknown.p6
