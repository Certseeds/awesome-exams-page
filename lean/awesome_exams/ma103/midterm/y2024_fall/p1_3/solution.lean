module

public import awesome_exams.ma103.midterm.y2024_fall.p1_3.statement

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_3

open scoped Matrix

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro m n A
  exact Matrix.rank_transpose_mul_self A

end

end awesome_exams.ma103.midterm.y2024_fall.p1_3
