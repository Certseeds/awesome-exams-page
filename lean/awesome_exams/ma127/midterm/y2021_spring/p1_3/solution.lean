module

public import awesome_exams.ma127.midterm.y2021_spring.p1_3.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p1_3

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  unfold p1_3_stmt IsEllipticConeEquation
  refine ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x y z
  constructor <;> intro h <;> simpa using h

end

end awesome_exams.ma127.midterm.y2021_spring.p1_3
