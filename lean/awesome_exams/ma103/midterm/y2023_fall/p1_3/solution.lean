module

public import awesome_exams.ma103.midterm.y2023_fall.p1_3.statement
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2023_fall.p1_3

@[expose] public section

theorem p1_3 : p1_3_stmt := by
  intro t
  constructor
  · rintro ⟨c1, c2, c3, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h0 h1 h2
    linarith
  · rintro rfl
    refine ⟨2, 3, -1, ?_⟩
    ext i
    fin_cases i <;> norm_num

end

end awesome_exams.ma103.midterm.y2023_fall.p1_3
