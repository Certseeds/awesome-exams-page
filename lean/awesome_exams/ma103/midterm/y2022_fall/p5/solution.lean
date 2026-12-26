module

public import awesome_exams.ma103.midterm.y2022_fall.p5.statement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma103.midterm.y2022_fall.p5

public section

theorem p5 : p5_stmt := by
  intro p
  constructor
  · rintro ⟨⟨h1, h2⟩, horth⟩
    have h0 : p 0 = 2 / 13 := by
      have horth' := horth ![1, -4, 3] (by simp [lineL]; norm_num)
      simp [Fin.sum_univ_three, vecB] at horth'
      linarith
    have h3 : p 1 = -8 / 13 := by linarith
    have h4 : p 2 = 6 / 13 := by linarith
    ext i
    fin_cases i <;> simp [h0, h3, h4]
  · rintro rfl
    constructor
    · simp [lineL]
      norm_num
    · intro q hq
      simp [lineL] at hq
      simp [Fin.sum_univ_three, vecB]
      nlinarith [hq.1, hq.2]

end

end awesome_exams.ma103.midterm.y2022_fall.p5
