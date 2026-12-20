module

public import awesome_exams.ma117.final.y2021_fall.p2_3.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2021_fall.p2_3

public section

theorem p2_3 : p2_3_stmt := by
  unfold p2_3_stmt simpson2_3 value2_3 node2_3
  norm_num

end

end awesome_exams.ma117.final.y2021_fall.p2_3
