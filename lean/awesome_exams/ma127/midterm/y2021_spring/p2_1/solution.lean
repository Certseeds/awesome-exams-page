module

public import awesome_exams.ma127.midterm.y2021_spring.p2_1.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_1

@[expose] public section

theorem p2_1 : p2_1_stmt := by
  intro a b c ha hb hc hsum
  simp only [dot3, IsUnitVec3, Fin.sum_univ_three] at ha hb hc hsum ⊢
  have h0 := hsum (0 : Fin 3)
  have h1 := hsum (1 : Fin 3)
  have h2 := hsum (2 : Fin 3)
  nlinarith [sq_nonneg (a 0 + b 0 + c 0), sq_nonneg (a 1 + b 1 + c 1),
    sq_nonneg (a 2 + b 2 + c 2), h0, h1, h2, ha, hb, hc]

end

end awesome_exams.ma127.midterm.y2021_spring.p2_1
