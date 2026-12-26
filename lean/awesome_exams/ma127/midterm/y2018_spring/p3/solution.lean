module

public import awesome_exams.ma127.midterm.y2018_spring.p3.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p3

@[expose] public section

theorem p3 : p3_stmt := by
  constructor
  · refine ⟨2, ?_⟩
    norm_num [dist3]
  · rintro _ ⟨t, rfl⟩
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (t - 2)]

end

end awesome_exams.ma127.midterm.y2018_spring.p3
