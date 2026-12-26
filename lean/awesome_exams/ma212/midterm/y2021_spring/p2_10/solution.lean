module

public import awesome_exams.ma212.midterm.y2021_spring.p2_10.statement
import Aesop.Main
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false
set_option linter.style.haveILetI false
set_option linter.style.longLine false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_10

open MeasureTheory

@[expose] public section

theorem p2_10 : p2_10_stmt := by
  intro Ω _ P _ A B h
  rcases h with ⟨hAm, hBm, hInter, hA, hB⟩
  have hunion := measureReal_union_add_inter (μ := P) (s := A) (t := B) hBm
  rw [hInter, hA, hB] at hunion
  linarith

end

end awesome_exams.ma212.midterm.y2021_spring.p2_10
