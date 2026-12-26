module

public import awesome_exams.ma103.midterm.y2024_spring.p2_1.statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_spring.p2_1

open scoped Matrix

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro a b
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matA, matAinv, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp
      ring

end

end awesome_exams.ma103.midterm.y2024_spring.p2_1
