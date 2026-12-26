module

public import awesome_exams.ma127.midterm.y2024_spring.p1_2.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.midterm.y2024_spring.p1_2

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt IsHyperboloidOneSheetEquation
  exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, fun x y z => by
    rw [show (1 : ℝ) * x ^ 2 + 1 * y ^ 2 - 1 * z ^ 2 = x ^ 2 + y ^ 2 - z ^ 2 by ring]⟩

end

end awesome_exams.ma127.midterm.y2024_spring.p1_2
