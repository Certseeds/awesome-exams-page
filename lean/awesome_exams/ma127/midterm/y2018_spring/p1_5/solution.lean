module

public import awesome_exams.ma127.midterm.y2018_spring.p1_5.statement
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_5

@[expose] public section

theorem p1_5 : p1_5_stmt := by
  unfold p1_5_stmt IsHyperbolicParaboloidGraph
  refine ⟨-1, 0, 1, 0, 0, 0, ?_, ?_⟩
  · norm_num
  · intro x y
    ring

end

end awesome_exams.ma127.midterm.y2018_spring.p1_5
