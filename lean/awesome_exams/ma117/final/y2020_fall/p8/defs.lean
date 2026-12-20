module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p8

@[expose] public section

/-!
# MA117 2020 秋 期末 第 8 题（计算题）的给定对象

原题面：计算下列积分：
- 8-1：$\int_{\pi/6}^{\pi/3}\csc^3x\,dx$；
- 8-2：$\int\sqrt{\frac{x}{x-2}}\,dx$，其中 $x>2$；
- 8-3：$\int_1^e\ln^3x\,dx$；
- 8-4：$\int_1^{+\infty}\frac{(x+2)\ln(x^2+1)}{x^3}\,dx$。

各小题结果：
- 8-1：被积函数为 $\csc^3x=\frac{1}{\sin^3x}$（即 `integrand8_1 x = 1/sin^3 x`）。
  由
  $\int\csc^3x\,dx=\frac12\bigl(-\csc x\cot x+\ln|\csc x-\cot x|\bigr)+C$，
  代入下限 $\pi/6$ 与上限 $\pi/3$ 得
  $$
  \int_{\pi/6}^{\pi/3}\csc^3x\,dx
  =\sqrt3-\frac13-\frac12\ln(2-\sqrt3)-\frac14\ln3.
  $$
- 8-2：令 $t=\sqrt{x-2}>0$，则 $x=t^2+2$，
  $\sqrt{\frac{x}{x-2}}\,dx=2\sqrt{t^2+2}\,dt$，
  故原函数为
  $$\sqrt{x-2}\sqrt x+2\ln(\sqrt{x-2}+\sqrt x)+C.$$
- 8-3：分部积分三次得原函数
  $x\ln^3x-3x\ln^2x+6x\ln x-6x$，代入上下限得
  $\int_1^e\ln^3x\,dx=6-2e$。
- 8-4：被积函数在 $[1,+\infty)$ 上恒正且
  $\frac{(x+2)\ln(x^2+1)}{x^3}\sim 2\frac{\ln x}{x^2}$（$x\to+\infty$），
  故收敛。分部积分计算得
  $$\int_1^{+\infty}\frac{(x+2)\ln(x^2+1)}{x^3}\,dx
  =3\ln2+\frac\pi2.$$
-/

/-- 8-1 的被积函数 $\csc^3x=\dfrac1{\sin^3x}$。 -/
noncomputable def integrand8_1 (x : ℝ) : ℝ :=
  1 / (Real.sin x) ^ 3

/-- 8-2 的一个原函数
$\sqrt{x-2}\sqrt x+2\ln(\sqrt{x-2}+\sqrt x)$。 -/
noncomputable def antideriv8_2 (x : ℝ) : ℝ :=
  Real.sqrt (x - 2) * Real.sqrt x +
    2 * Real.log (Real.sqrt (x - 2) + Real.sqrt x)

/-- 8-4 的被积函数 $\dfrac{(x+2)\ln(x^2+1)}{x^3}$。 -/
noncomputable def integrand8_4 (x : ℝ) : ℝ :=
  ((x + 2) * Real.log (x ^ 2 + 1)) / x ^ 3

end

end awesome_exams.ma117.final.y2020_fall.p8
