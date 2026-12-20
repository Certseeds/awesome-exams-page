module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p7

@[expose] public section

/-!
# MA117 2022 秋 期末 第 7 题（计算题）的给定对象

原题面：计算下列积分：
- 7-1：$\displaystyle\int x\tan^2x\,dx$；
- 7-2：$\displaystyle\int_0^{+\infty}\frac{\tan^{-1}(e^x)}{e^{2x}}\,dx$；
- 7-3：$\displaystyle\int_1^{\sqrt3}\frac{dx}{x(1+x^2)^2}$；
- 7-4：$\displaystyle\int\frac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}\,dx$。

7-1：原函数
$$F(x)=x\tan x+\ln|\cos x|-\frac{x^2}2+C.$$
在 $\cos x\ne0$ 的区间上求导：
$\tan x+x\sec^2x-\tan x-x=x(\sec^2x-1)=x\tan^2x$。

7-2：令原函数
$$F(x)=-\frac12 e^{-2x}\arctan(e^x)-\frac12 e^{-x}+\frac12\arctan(e^{-x}),$$
直接求导可得
$$F'(x)=e^{-2x}\arctan(e^x)-\frac12 e^{-2x}\frac{e^x}{1+e^{2x}}
  +\frac12 e^{-x}-\frac12\frac{e^{-x}}{1+e^{-2x}}
  =\frac{\arctan(e^x)}{e^{2x}}.$$
由 $F(0)=-\frac\pi8-\frac12+\frac\pi8=-\frac12$ 且 $\lim_{x\to+\infty}F(x)=0$，
得
$$\int_0^{+\infty}\frac{\arctan(e^x)}{e^{2x}}\,dx=0-\left(-\frac12\right)=\frac12.$$

7-3：部分分式
$$\frac1{x(1+x^2)^2}=\frac1x-\frac x{1+x^2}-\frac x{(1+x^2)^2},$$
原函数
$$F(x)=\ln x-\frac12\ln(1+x^2)+\frac1{2(1+x^2)}.$$
代入上下限得
$F(\sqrt3)-F(1)=\frac12\ln\frac32-\frac18$。

7-4：分部积分，取 $u=\ln(1-x^2)$、
$dv=\frac{dx}{x^2\sqrt{1-x^2}}$，则 $v=-\frac{\sqrt{1-x^2}}x$，得
$$F(x)=-\frac{\sqrt{1-x^2}}x\ln(1-x^2)-2\arcsin x+C.$$
在 $|x|<1,\ x\ne0$ 上求导即得被积函数
$\frac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}$。
-/

/-- 7-1 的被积函数 $x\tan^2x$。 -/
noncomputable def integrand7_1 (x : ℝ) : ℝ :=
  x * (Real.tan x) ^ 2

/-- 7-1 的一个原函数 $x\tan x+\ln|\cos x|-\dfrac{x^2}2$。 -/
noncomputable def antideriv7_1 (x : ℝ) : ℝ :=
  x * Real.tan x + Real.log |Real.cos x| - x ^ 2 / 2

/-- 7-2 的被积函数 $\dfrac{\arctan(e^x)}{e^{2x}}$。 -/
noncomputable def integrand7_2 (x : ℝ) : ℝ :=
  Real.arctan (Real.exp x) / Real.exp (2 * x)

/-- 7-3 的被积函数 $\dfrac1{x(1+x^2)^2}$。 -/
noncomputable def integrand7_3 (x : ℝ) : ℝ :=
  1 / (x * (1 + x ^ 2) ^ 2)

/-- 7-4 的被积函数 $\dfrac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}$。 -/
noncomputable def integrand7_4 (x : ℝ) : ℝ :=
  Real.log (1 - x ^ 2) / (x ^ 2 * Real.sqrt (1 - x ^ 2))

/-- 7-4 的一个原函数
$-\dfrac{\sqrt{1-x^2}}x\ln(1-x^2)-2\arcsin x$。 -/
noncomputable def antideriv7_4 (x : ℝ) : ℝ :=
  -(Real.sqrt (1 - x ^ 2) / x) * Real.log (1 - x ^ 2) -
    2 * Real.arcsin x

end

end awesome_exams.ma117.final.y2022_fall.p7
