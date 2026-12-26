module

public import awesome_exams.ma103.midterm.y2022_fall.p3.statement
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p3

public section

theorem p3 : p3_stmt := by
  intro s2 n
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    norm_num [matH] at h0 h1 h2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matH]

end

end awesome_exams.ma103.midterm.y2022_fall.p3
