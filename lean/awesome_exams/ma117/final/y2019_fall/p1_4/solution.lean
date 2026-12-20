module

public import awesome_exams.ma117.final.y2019_fall.p1_4.statement
import Mathlib.Topology.Algebra.Ring.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.final.y2019_fall.p1_4

public section

theorem p1_4 : p1_4_stmt := by
  intro f a h
  have h2 : ContinuousAt (fun x : ℝ => |f x| ^ 2) a := h.pow 2
  simpa [sq_abs] using h2

end

end awesome_exams.ma117.final.y2019_fall.p1_4
