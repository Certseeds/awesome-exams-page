module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 4 题（计算题）的给定对象

原题面：求微分方程
$$xy'+(x-2)y=3x^3e^{-x},\quad x>0,$$
满足 $y(1)=0$ 的特解。

答案：$y(x)=3x^2(x-1)e^{-x}$。

推理：$x>0$ 时方程化为
$y'+\left(1-\frac2x\right)y=3x^2e^{-x}$。积分因子
$\mu(x)=e^{\int(1-\frac2x)\,dx}=e^xx^{-2}$，于是
$$(e^xx^{-2}y)'=e^xx^{-2}\cdot3x^2e^{-x}=3,$$
故 $e^xx^{-2}y=3x+C$，即 $y=(3x^3+Cx^2)e^{-x}$。由 $y(1)=0$ 得
$C=-3$，所以 $y=3x^2(x-1)e^{-x}$。
-/

/-- 第 4 题的特解 $y(x)=3x^2(x-1)e^{-x}$。 -/
noncomputable def p4Sol (x : ℝ) : ℝ :=
  3 * x ^ 2 * (x - 1) * Real.exp (-x)

/-- $y$ 在 $(0,+\infty)$ 上可导、满足方程 $xy'+(x-2)y=3x^3e^{-x}$，
且 $y(1)=0$。 -/
def IsSolution4 (y : ℝ → ℝ) : Prop :=
  y 1 = 0 ∧ ∀ x : ℝ, 0 < x →
    DifferentiableAt ℝ y x ∧
      x * deriv y x + (x - 2) * y x = 3 * x ^ 3 * Real.exp (-x)

end

end awesome_exams.ma117.final.y2020_fall.p4
