module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_2

@[expose] public section

/-- 第 1-2 题的反例函数：在 `-1` 与 `0` 处取值 `-2`，其余点取值 `x` 本身。 -/
noncomputable def fBad (x : ℝ) : ℝ :=
  if x = -1 ∨ x = 0 then -2 else x

end

end awesome_exams.ma117.midterm.y2019_fall.p1_2
