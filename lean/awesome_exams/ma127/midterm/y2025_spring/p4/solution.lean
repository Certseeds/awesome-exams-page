module

public import awesome_exams.ma127.midterm.y2025_spring.p4.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2025_spring.p4

@[expose] public section

theorem p4 : p4_stmt := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b c h1 h2
  refine ⟨a, rfl, ?_, ?_⟩ <;> linarith

end

end awesome_exams.ma127.midterm.y2025_spring.p4
