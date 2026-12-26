module

public import awesome_exams.ma127.midterm.y2019_spring.p2_1.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_1

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro a b _ _ hdot
  simp only [normSq3, dot3, Fin.sum_univ_three] at hdot ⊢
  nlinarith [hdot]

end

end awesome_exams.ma127.midterm.y2019_spring.p2_1
