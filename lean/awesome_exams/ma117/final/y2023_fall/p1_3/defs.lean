module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p1_3

@[expose] public section

/-!
# MA117 2023 秋 期末 选择题 1-3 的给定对象

题面隐函数曲线
$$e^{x-y}+x(x+2y)=x+\sin x+1.$$
点 $(0,0)$ 满足该方程：$e^0+0=1=0+0+1$。
-/

/-- 第 1-3 题曲线方程 $e^{x-y}+x(x+2y)=x+\sin x+1$。 -/
noncomputable def rel1_3 (x y : ℝ) : Prop :=
  Real.exp (x - y) + x * (x + 2 * y) = x + Real.sin x + 1

end

end awesome_exams.ma117.final.y2023_fall.p1_3
