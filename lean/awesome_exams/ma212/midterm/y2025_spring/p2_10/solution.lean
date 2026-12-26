module

public import awesome_exams.ma212.midterm.y2025_spring.p2_10.statement
import Mathlib.MeasureTheory.Measure.Real
import Aesop.Main

set_option linter.style.header false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_10

open MeasureTheory

@[expose] public section

theorem p2_10 : p2_10_stmt := by
  intro Ω _ P _ A B hA hB hInter hPA hPB
  unfold unionProb210
  have h := measureReal_union_add_inter (μ := P) (s := A) (t := B) hB
  linarith

end

end awesome_exams.ma212.midterm.y2025_spring.p2_10
