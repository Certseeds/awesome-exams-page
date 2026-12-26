module

public import awesome_exams.ma102a.midterm.y2021_spring.p5.statement

import Mathlib.Data.EReal.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma102a.midterm.y2021_spring.p5

public section

theorem p5_1 : p5_1_stmt := by
  intro n F G _ hF _ hG
  simpa [Set.sdiff_eq] using hF.inter hG.isClosed_compl

theorem p5_2 : p5_2_stmt := by
  intro n F G _ hF _ hG
  exact hG.sdiff hF

theorem p5 : p5_stmt := ⟨p5_1, p5_2⟩

end

end awesome_exams.ma102a.midterm.y2021_spring.p5
