module

public import awesome_exams.ma212.midterm.y2025_spring.p1_1.statement
import Mathlib.Tactic.NormNum.Core

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_1

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  unfold p1_1_stmt groupWays11
  norm_num [Nat.choose]

end

end awesome_exams.ma212.midterm.y2025_spring.p1_1
