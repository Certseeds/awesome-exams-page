module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p10

@[expose] public section

/-!
# MA117 2018 秋 期末 第十题（函数作图分析）的给定对象

题面函数
$$y=x(6-2x)^2=4x^3-24x^2+36x.$$
-/

/-- 第十题中的函数 $y=x(6-2x)^2$。 -/
noncomputable def y (x : ℝ) : ℝ :=
  x * (6 - 2 * x) ^ 2

end

end awesome_exams.ma117.final.y2018_fall.p10
