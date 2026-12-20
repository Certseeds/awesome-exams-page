module

public import awesome_exams.ma117.final.y2022_fall.p2_3.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.CharZero

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2022_fall.p2_3

public section

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt
  norm_num [Nat.iterate, eulerStep2_3, f2_3]

end

end awesome_exams.ma117.final.y2022_fall.p2_3
