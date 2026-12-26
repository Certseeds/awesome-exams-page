module

public import awesome_exams.ma102a.midterm.y2024_spring.p4.statement
import Mathlib.Topology.Compactness.Compact

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2024_spring.p4

public section

theorem p4 : p4_stmt := by
  intro n m _ C hC
  exact isCompact_iUnion (fun i => hC i)

end

end awesome_exams.ma102a.midterm.y2024_spring.p4
