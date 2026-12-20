module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p5

@[expose] public section

/-!
# MA117 2018 秋 期末 第五题（参数极限）的给定对象

题面给定的含参数函数
$$F_{a,b}(x)=\frac{\tan(2x)}{x^3}+\frac{a}{x^2}+\frac{\sin(bx)}{x}.$$
-/

/-- 第 5 题中含参数 $a,b$ 的函数
$F_{a,b}(x)=\dfrac{\tan(2x)}{x^3}+\dfrac{a}{x^2}+\dfrac{\sin(bx)}{x}$。 -/
noncomputable def F (a b x : ℝ) : ℝ :=
  Real.tan (2 * x) / x ^ 3 + a / x ^ 2 + Real.sin (b * x) / x

end

end awesome_exams.ma117.final.y2018_fall.p5
