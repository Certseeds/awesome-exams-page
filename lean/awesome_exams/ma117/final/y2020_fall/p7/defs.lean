module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p7

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 7 题（计算题）的给定对象

原题面：若 $y=\int_{x^2+1}^{2x^2+3}t\tan\sqrt{x+t}\,dt$，求 $\frac{dy}{dx}$。

令 $g(x,t)=t\tan\sqrt{x+t}$，$a(x)=x^2+1$，$b(x)=2x^2+3$，
$$y(x)=\int_{a(x)}^{b(x)}g(x,t)\,dt.$$
由 Leibniz 积分求导公式（变限积分求导），在 $x+t>0$ 且
$\cos\sqrt{x+t}\ne0$ 对 $t\in[a(x),b(x)]$ 成立时，
$$y'(x)=g(x,b(x))b'(x)-g(x,a(x))a'(x)
+\int_{a(x)}^{b(x)}\frac{\partial g}{\partial x}(x,t)\,dt.$$
其中 $b'(x)=4x$，$a'(x)=2x$，且
$$\frac{\partial g}{\partial x}=t\sec^2\sqrt{x+t}\cdot\frac1{2\sqrt{x+t}}
=\frac{t}{2\sqrt{x+t}\cos^2\sqrt{x+t}}.$$
故
$$y'(x)=4x(2x^2+3)\tan\sqrt{2x^2+3+x}
-2x(x^2+1)\tan\sqrt{x^2+1+x}
+\int_{x^2+1}^{2x^2+3}\frac{t}{2\sqrt{x+t}\cos^2\sqrt{x+t}}\,dt.$$
注意题面未注明定义域：$\tan\sqrt{x+t}$ 在 $\sqrt{x+t}=\frac\pi2+k\pi$ 有极点，
故上述求导公式在满足 $\cos\sqrt{x+t}\ne0$ 的 $x$ 上成立（例如 $x\in(1,2)$ 时
$\sqrt{x+t}\in[\sqrt3,\sqrt{13}]\subset(\frac\pi2,\frac{3\pi}2)$）。
由于 $x+t\ge x^2+x+1>0$ 对所有 $x$ 与 $t\in[a(x),b(x)]$ 恒成立，平方根总良定义。
-/

/-- 第 7 题的被积函数 $g(x,t)=t\tan\sqrt{x+t}$。 -/
noncomputable def f7 (x t : ℝ) : ℝ := t * Real.tan (Real.sqrt (x + t))

/-- 第 7 题的变限积分函数
$y(x)=\int_{x^2+1}^{2x^2+3}t\tan\sqrt{x+t}\,dt$。 -/
noncomputable def y7 (x : ℝ) : ℝ :=
  ∫ t in (x ^ 2 + 1)..(2 * x ^ 2 + 3), f7 x t

end

end awesome_exams.ma117.final.y2020_fall.p7
