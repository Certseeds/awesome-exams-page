module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p4

@[expose] public section

/-!
# MA117 2021 秋 期末 第 4 题（计算题）的给定对象

原题面：求解一阶线性微分方程
$$xy'-y=2x\ln x,\qquad x>0.$$

答案：$y=x\ln^2x+Cx$，其中 $C\in\mathbb R$ 为任意常数。

推导：当 $x>0$ 时方程等价于
$$y'-\frac yx=2\ln x.$$
取积分因子 $\mu(x)=e^{\int(-1/x)\,dx}=1/x$，则
$$\left(\frac yx\right)'=\frac{xy'-y}{x^2}=\frac{2\ln x}{x}.$$
积分得 $\dfrac yx=\ln^2x+C$（因 $\int\frac{2\ln x}{x}\,dx=\ln^2x+C$），
故 $y=x\ln^2x+Cx$。
-/

/-- 第 4 题的通解族 $y_C(x)=x\ln^2x+Cx$。 -/
noncomputable def p4Family (C x : ℝ) : ℝ :=
  x * (Real.log x) ^ 2 + C * x

/-- `y` 在 $(0,+\infty)$ 上满足题设微分方程
$x y'-y=2x\ln x$（等价地 $y'=y/x+2\ln x$）。 -/
def IsSolution4 (y : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → HasDerivAt y (y x / x + 2 * Real.log x) x

end

end awesome_exams.ma117.final.y2021_fall.p4
