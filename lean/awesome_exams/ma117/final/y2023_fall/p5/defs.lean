module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p5

@[expose] public section

/-!
# MA117 2023 秋 期末 第五题 的给定对象

一阶线性初值问题
$$\frac{dy}{dx}+xy=x^3,\qquad y(0)=-6.$$
积分因子为 $e^{x^2/2}$，通解 $y=x^2-2+C e^{-x^2/2}$；
由初值 $y(0)=-6$ 得 $C=-4$，特解为
$$y=x^2-2-4e^{-x^2/2}.$$
-/

/-- 第 5 题初值问题的特解 $y=x^2-2-4e^{-x^2/2}$。 -/
noncomputable def sol5 (x : ℝ) : ℝ :=
  x ^ 2 - 2 - 4 * Real.exp (-(x ^ 2 / 2))

end

end awesome_exams.ma117.final.y2023_fall.p5
