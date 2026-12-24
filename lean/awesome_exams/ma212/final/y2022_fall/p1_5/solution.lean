module

public import awesome_exams.ma212.final.y2022_fall.p1_5.statement
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma212.final.y2022_fall.p1_5

public section

theorem p1_5 : p1_5_stmt := by
  constructor
  · constructor
    · intro v1 v2
      unfold hypD0 hypD1
      constructor <;> intro h <;> linarith
    · intro v1 v2
      rfl
  · constructor
    · intro h
      have h' := h.2 0 0
      norm_num [hypA1] at h'
    · constructor
      · intro h
        have h' := h.2 0 1
        norm_num [hypB1] at h'
      · intro h
        have h' := h.2 0 0
        norm_num [hypC1] at h'

end

end awesome_exams.ma212.final.y2022_fall.p1_5
