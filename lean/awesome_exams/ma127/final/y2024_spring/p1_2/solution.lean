module

public import awesome_exams.ma127.final.y2024_spring.p1_2.statement

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma127.final.y2024_spring.p1_2

public section

theorem p1_2 : p1_2_stmt := by
  unfold p1_2_stmt grad12 partialX12 partialY12 f12
  norm_num

end

end awesome_exams.ma127.final.y2024_spring.p1_2
