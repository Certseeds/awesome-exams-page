module

public import awesome_exams.ma212.midterm.y2020_unknown.p3_2.statement
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_2

@[expose] public section

theorem p3_2 : p3_2_stmt := by
  intro k hk
  unfold hitProb32 at hk
  have hk50 : k = 50 := by
    field_simp at hk
    linarith
  subst hk50
  simp only [hitProb32, missAll32]
  norm_num

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_2
