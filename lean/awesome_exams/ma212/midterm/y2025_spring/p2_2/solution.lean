module

public import awesome_exams.ma212.midterm.y2025_spring.p2_2.statement
import Mathlib.Tactic.NormNum.NatFactorial

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_2

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  unfold p2_2_stmt probX622 favorableDraws22 totalDraws22
  norm_num [Nat.choose, Nat.factorial]

end

end awesome_exams.ma212.midterm.y2025_spring.p2_2
