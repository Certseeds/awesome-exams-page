module

public import awesome_exams.ma103.midterm.y2024_fall.p2_3.statement
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_3

open scoped Matrix

@[expose] public section

theorem p2_3 : p2_3_stmt := by
  intro b
  ext i
  fin_cases i <;> simp [matP, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end

end awesome_exams.ma103.midterm.y2024_fall.p2_3
