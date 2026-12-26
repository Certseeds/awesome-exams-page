module

public import awesome_exams.ma212.midterm.y2020_unknown.p1_1.statement
import Mathlib.MeasureTheory.Measure.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_1

open MeasureTheory

@[expose] public section

theorem p1_1 : p1_1_stmt := by
  intro Ω _ P _ A B hA hB hdisj hPA hPB
  unfold condProb11
  have hzero : P.real (A ∩ B) = 0 := by
    have hempty : A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hempty, measureReal_empty]
  rw [hzero, zero_div]

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_1
