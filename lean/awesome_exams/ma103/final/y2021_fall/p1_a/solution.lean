module

public import awesome_exams.ma103.final.y2021_fall.p1_a.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.final.y2021_fall.p1_a

public section

theorem p1_a : p1_a_stmt := by
  intro E _ _ _ S T hS hT
  exact hS.add hT

end

end awesome_exams.ma103.final.y2021_fall.p1_a
