module

public import awesome_exams.ma117.midterm.y2019_fall.p10.statement
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2019_fall.p10

@[expose] public section

theorem p10 : p10_stmt := by
  intro f a b hab hc hd
  exact exists_deriv_eq_slope f hab hc hd

end

end awesome_exams.ma117.midterm.y2019_fall.p10
