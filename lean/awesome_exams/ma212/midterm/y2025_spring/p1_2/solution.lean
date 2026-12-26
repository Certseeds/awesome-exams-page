module

public import awesome_exams.ma212.midterm.y2025_spring.p1_2.statement
import Mathlib.MeasureTheory.Measure.Real
import Aesop.Main

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_2

open MeasureTheory

@[expose] public section

theorem p1_2 : p1_2_stmt := by
  intro Ω _ P _ A B hA hB hPA hPB hUnion
  unfold interProb12
  have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  linarith

end

end awesome_exams.ma212.midterm.y2025_spring.p1_2
