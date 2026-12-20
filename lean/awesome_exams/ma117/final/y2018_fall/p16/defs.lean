module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p16

@[expose] public section

/-!
# MA117 2018 秋 期末 第十六题（一阶线性微分方程）的给定对象

题面微分方程
$$\frac{dy}{dx}=xy+3x-2y-6=(x-2)(y+3).$$
定义右端函数 `rhs x y = x * y + 3 * x - 2 * y - 6`。
-/

/-- 第 16 题微分方程的右端 $xy+3x-2y-6$。 -/
noncomputable def rhs (x y : ℝ) : ℝ :=
  x * y + 3 * x - 2 * y - 6

end

end awesome_exams.ma117.final.y2018_fall.p16
