module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2023_fall.p7

@[expose] public section

/-!
# MA117 2023 秋 期末 第七题 的给定对象

四个积分的被积函数及 7-3 的原函数：
- 7-1：$\sin^2x\cos^3x$ 在 $[0,\pi/2]$ 上积分为 $2/15$；
- 7-2：$\dfrac{\ln x}{x^2}$ 在 $[1,+\infty)$ 上反常积分为 $1$；
- 7-3：$\dfrac{x^2-2x+5}{(x^2+1)(x-1)^2}$ 的不定积分。部分分式分解为
  $$\frac{2x+1}{x^2+1}-\frac{2}{x-1}+\frac{2}{(x-1)^2},$$
  原函数可取
  $$\ln(x^2+1)+\arctan x-2\ln|x-1|-\frac{2}{x-1},$$
  定义域为 $x\ne1$；
- 7-4：$\dfrac{|x|}{1+\sin x}$ 在 $[-\pi/4,\pi/4]$ 上积分为
  $\dfrac\pi2-\ln2$。
-/

/-- 第 7-1 题的被积函数 $\sin^2x\cos^3x$。 -/
noncomputable def integrand7_1 (x : ℝ) : ℝ :=
  Real.sin x ^ 2 * Real.cos x ^ 3

/-- 第 7-2 题的被积函数 $\dfrac{\ln x}{x^2}$。 -/
noncomputable def integrand7_2 (x : ℝ) : ℝ :=
  Real.log x / x ^ 2

/-- 第 7-3 题的被积函数
$\dfrac{x^2-2x+5}{(x^2+1)(x-1)^2}$。 -/
noncomputable def integrand7_3 (x : ℝ) : ℝ :=
  (x ^ 2 - 2 * x + 5) / ((x ^ 2 + 1) * (x - 1) ^ 2)

/-- 第 7-3 题的一个原函数
$\ln(x^2+1)+\arctan x-2\ln|x-1|-\dfrac{2}{x-1}$，
定义域 $x\ne1$。 -/
noncomputable def antideriv7_3 (x : ℝ) : ℝ :=
  Real.log (x ^ 2 + 1) + Real.arctan x -
    2 * Real.log |x - 1| - 2 / (x - 1)

/-- 第 7-4 题的被积函数 $\dfrac{|x|}{1+\sin x}$。 -/
noncomputable def integrand7_4 (x : ℝ) : ℝ :=
  |x| / (1 + Real.sin x)

end

end awesome_exams.ma117.final.y2023_fall.p7
