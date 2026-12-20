module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p4

@[expose] public section

/-!
# MA117 2023 秋 期末 第四题 的给定对象

题面函数
$$y=\frac{x^2+4}{2x}=\frac x2+\frac2x,$$
自然定义域为 $x\ne0$。可算出
$$f'(x)=\frac12-\frac2{x^2}=\frac{x^2-4}{2x^2},\qquad
f''(x)=\frac4{x^3}.$$
- 驻点 $x=\pm2$；$f(-2)=-2$ 为局部极大值，$f(2)=2$ 为局部极小值；
- 在 $(0,+\infty)$ 上 $f''>0$（向上凹/严格凸），
  在 $(-\infty,0)$ 上 $f''<0$（向下凹/严格凹）。
-/

/-- 第 4 题函数 $f(x)=\dfrac{x^2+4}{2x}$（定义域 $x\ne0$）。 -/
noncomputable def f4 (x : ℝ) : ℝ :=
  (x ^ 2 + 4) / (2 * x)

end

end awesome_exams.ma117.final.y2023_fall.p4
