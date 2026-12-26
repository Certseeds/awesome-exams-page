module

public import awesome_exams.ma127.midterm.y2021_spring.p2_2.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_2

@[expose] public section

theorem p2_2 : p2_2_stmt := by
  intro c hA hB hD
  simp [dot3, vecA, vecB, vecD, Fin.sum_univ_three] at hA hB hD
  funext i
  fin_cases i
  · simp [vecC]
    nlinarith
  · simp [vecC]
    nlinarith
  · simp [vecC]
    nlinarith

end

end awesome_exams.ma127.midterm.y2021_spring.p2_2
