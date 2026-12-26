module

public import awesome_exams.ma103.midterm.y2025_spring.p2_1.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_1

open scoped Matrix

public section

theorem p2_1 : p2_1_stmt := by
  unfold p2_1_stmt
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [matA, matAinv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_1
