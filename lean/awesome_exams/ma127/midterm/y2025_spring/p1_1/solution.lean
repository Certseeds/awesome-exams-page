module

public import awesome_exams.ma127.midterm.y2025_spring.p1_1.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  refine ⟨2, 0, 1, 0, 0, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x y
  ring

end

end awesome_exams.ma127.midterm.y2025_spring.p1_1
