module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p3

@[expose] public section

/-!
# MA117 2022 秋 期末 第 3 题（计算题）的给定对象

原题面：求解一阶线性微分方程
$$xy'+2y=x^2+1,\qquad x>0.$$

求解：$x>0$ 时将方程化为
$$y'+\frac2x y=x+\frac1x.$$
积分因子 $\mu(x)=e^{\int\frac2x dx}=x^2$，于是
$$(x^2y)'=x^3+x\implies x^2y=\frac{x^4}4+\frac{x^2}2+C,$$
故通解为
$$y(x)=\frac{x^2}4+\frac12+\frac{C}{x^2},\qquad C\in\mathbb R.$$
验证：$y'=\frac x2-\frac{2C}{x^3}$，从而
$xy'+2y=(\frac{x^2}2-\frac{2C}{x^2})+(\frac{x^2}2+1+\frac{2C}{x^2})=x^2+1$。
-/

/-- 第 3 题方程的通解族 $y_C(x)=\dfrac{x^2}4+\dfrac12+\dfrac{C}{x^2}$（$x>0$）。 -/
noncomputable def sol3 (C x : ℝ) : ℝ :=
  x ^ 2 / 4 + 1 / 2 + C / x ^ 2

/-- “$y$ 在 $(0,+\infty)$ 上是微分方程 $xy'+2y=x^2+1$ 的解”。 -/
noncomputable def IsSolution3 (y : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    DifferentiableAt ℝ y x ∧
      x * deriv y x + 2 * y x = x ^ 2 + 1

end

end awesome_exams.ma117.final.y2022_fall.p3
