module

public import awesome_exams.ma127.final.y2023_spring.p2_2.statement
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.NormNum.NatFactorial

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2023_spring.p2_2

public section

theorem p2_2 : p2_2_stmt := by
  intro f hf
  have h6 := hf 6
  have hc : maclaurinCoeff22 6 = 1 / 48 := by
    unfold maclaurinCoeff22
    norm_num
  rw [hc] at h6
  norm_num [Nat.factorial] at h6
  linarith

end

end awesome_exams.ma127.final.y2023_spring.p2_2
