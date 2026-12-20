module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第四题（变限积分函数的单调区间）的给定对象

题面给定函数
$$f(x)=\int_1^{x^2}(x^2-t)e^{-t^2}\,dt.$$
这里把它定义为实函数 `f : ℝ → ℝ`。
-/

/-- 第 4 题给定函数 $f(x)=\int_1^{x^2}(x^2-t)e^{-t^2}\,dt$。 -/
noncomputable def f (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..(x ^ 2), (x ^ 2 - t) * Real.exp (-(t ^ 2))

end

end awesome_exams.ma117.final.y2018_fall.p4
