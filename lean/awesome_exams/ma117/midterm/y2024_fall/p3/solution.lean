module

public import awesome_exams.ma117.midterm.y2024_fall.p3.statement
import Mathlib.Algebra.Order.Star.Real

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma117.midterm.y2024_fall.p3

public section

theorem p3 : p3_stmt := by
  unfold p3_stmt
  constructor
  · intro X Y _hX _hY hXY
    have hsq : 0 ≤ (X / 2 - Y) ^ 2 := sq_nonneg _
    have h : X ^ 2 / 4 - X * Y + Y ^ 2 ≥ 0 := by nlinarith [hsq]
    have hXY' : X * Y ≤ 1 := by nlinarith [hXY, h]
    nlinarith [hXY']
  · refine ⟨Real.sqrt 2, Real.sqrt 2 / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · positivity
    · positivity
    · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [h2]
    · ring
    · ring
    · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [h2]

end

end awesome_exams.ma117.midterm.y2024_fall.p3
