module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_5.statement

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_5

open scoped Matrix

public section

set_option linter.dupNamespace false in
theorem p2_5 : p2_5_stmt := by
  intro x
  have h0 : xHat 0 = 4 := rfl
  have h1 : xHat 1 = -5 := rfl
  simp only [Fin.sum_univ_three]
  norm_num [matA, vecB, xHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1] at *
  nlinarith [sq_nonneg (2 * x 0 + x 1 - 3), sq_nonneg (x 1 + 5)]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_5
