module

public import awesome_exams.ma117.final.y2022_fall.p7.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p7

open MeasureTheory

@[expose] public section

/-!
# MA117 2022 秋 期末 第 7 题（计算题）

原题面：计算下列积分：
- 7-1：$\displaystyle\int x\tan^2x\,dx$；
- 7-2：$\displaystyle\int_0^{+\infty}\frac{\tan^{-1}(e^x)}{e^{2x}}\,dx$；
- 7-3：$\displaystyle\int_1^{\sqrt3}\frac{dx}{x(1+x^2)^2}$；
- 7-4：$\displaystyle\int\frac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}\,dx$。

答案与形式化：
- 7-1：$\cos x\ne0$ 时
  $\left(x\tan x+\ln|\cos x|-\frac{x^2}2\right)'=x\tan^2x$；
  用 `HasDerivAt` 检验该原函数。
- 7-2：$\displaystyle\int_0^{+\infty}\frac{\arctan(e^x)}{e^{2x}}\,dx=\frac12$，
  同时给出 Lebesgue 可积性 `MeasureTheory.IntegrableOn`。
- 7-3：$\int_1^{\sqrt3}\frac{dx}{x(1+x^2)^2}
  =\frac12\ln\frac32-\frac18$。
- 7-4：在 $x\ne0,\ x^2<1$ 上验证
  $\left(-\frac{\sqrt{1-x^2}}x\ln(1-x^2)-2\arcsin x\right)'
  =\frac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}$。
-/

/-- 7-1：在 $\cos x\ne0$ 处，
$x\tan x+\ln|\cos x|-\frac{x^2}2$ 是 $x\tan^2x$ 的原函数。 -/
abbrev p7_1_stmt : Prop :=
  ∀ x : ℝ, Real.cos x ≠ 0 →
    HasDerivAt antideriv7_1 (integrand7_1 x) x

/-- 7-2：$\displaystyle\int_0^{+\infty}\frac{\arctan(e^x)}{e^{2x}}\,dx=\frac12$
（反常积分收敛且值为 $\frac12$）。 -/
abbrev p7_2_stmt : Prop :=
  MeasureTheory.IntegrableOn integrand7_2 (Set.Ioi (0 : ℝ)) ∧
    (∫ x in Set.Ioi (0 : ℝ), integrand7_2 x) = 1 / 2

/-- 7-3：$\int_1^{\sqrt3}\frac{dx}{x(1+x^2)^2}
=\frac12\ln\frac32-\frac18$。 -/
abbrev p7_3_stmt : Prop :=
  (∫ x in (1 : ℝ)..(Real.sqrt 3), integrand7_3 x) =
    (1 / 2 : ℝ) * Real.log (3 / 2) - 1 / 8

/-- 7-4：在 $x\ne0$ 且 $x^2<1$ 时，
$-\frac{\sqrt{1-x^2}}x\ln(1-x^2)-2\arcsin x$ 的导数为
$\frac{\ln(1-x^2)}{x^2\sqrt{1-x^2}}$。 -/
abbrev p7_4_stmt : Prop :=
  ∀ x : ℝ, x ≠ 0 → x ^ 2 < 1 →
    HasDerivAt antideriv7_4 (integrand7_4 x) x

/-- 第 7 题总命题：7-1 至 7-4 的合取。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt ∧ p7_3_stmt ∧ p7_4_stmt

end

end awesome_exams.ma117.final.y2022_fall.p7
