module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p14

@[expose] public section

/-!
# MA117 2018 秋 期末 第十四题（积分计算）的给定对象

题面四个积分中，三个不定积分的原函数分别记为 `F1`、`F2`、`F4`：
- 14(1)：$\displaystyle F_1(x)=2\sqrt{x-2}
  -2\sqrt3\arctan\sqrt{\frac{x-2}{3}}$，
  满足 $F_1'(x)=\dfrac{\sqrt{x-2}}{x+1}$（$x>2$）；
- 14(2)：$\displaystyle F_2(x)=x\tan x+\ln|\cos x|-\frac{x^2}{2}$，
  满足 $F_2'(x)=x\tan^2x$（$\cos x\ne0$）；
- 14(4)：$\displaystyle F_4(x)=x\sin x+\frac23\cos x+\frac19\cos^3x
  -\frac13x\sin^3x$，
  满足 $F_4'(x)=x\cos^3x$（$x\in\mathbb R$）。

14(3) 是定积分
$$\int_1^{\sqrt2}\frac{dx}{x\sqrt{x^4-1}}.$$
题意中的不定积分只要求某个原函数，省略任意常数 $C$。
-/

/-- 14(1) 的原函数 $F_1(x)=2\sqrt{x-2}-2\sqrt3\arctan\sqrt{(x-2)/3}$。 -/
noncomputable def F1 (x : ℝ) : ℝ :=
  2 * Real.sqrt (x - 2) -
    2 * Real.sqrt 3 * Real.arctan (Real.sqrt ((x - 2) / 3))

/-- 14(2) 的原函数 $F_2(x)=x\tan x+\ln|\cos x|-x^2/2$。 -/
noncomputable def F2 (x : ℝ) : ℝ :=
  x * Real.tan x + Real.log (|Real.cos x|) - x ^ 2 / 2

/-- 14(4) 的原函数
$F_4(x)=x\sin x+\frac23\cos x+\frac19\cos^3x-\frac13x\sin^3x$。 -/
noncomputable def F4 (x : ℝ) : ℝ :=
  x * Real.sin x + (2 / 3 : ℝ) * Real.cos x +
    (1 / 9 : ℝ) * (Real.cos x) ^ 3 -
    (1 / 3 : ℝ) * x * (Real.sin x) ^ 3

end

end awesome_exams.ma117.final.y2018_fall.p14
