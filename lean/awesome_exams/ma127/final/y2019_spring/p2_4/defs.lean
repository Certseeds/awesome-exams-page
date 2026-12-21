module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_4

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-4 的给定对象

题面函数
$$f(x,y)=2x^4+y^4-2x^2-2y^2.$$
其驻点为
$$\left(\pm\frac1{\sqrt2},\pm1\right),\quad
  (\pm\frac1{\sqrt2},0),\quad (0,\pm1),\quad (0,0).$$
-/

/-- 第 2-4 题的函数 $f(x,y)=2x^4+y^4-2x^2-2y^2$。 -/
def f2_4 (p : ℝ × ℝ) : ℝ :=
  2 * (p.1) ^ 4 + (p.2) ^ 4 - 2 * (p.1) ^ 2 - 2 * (p.2) ^ 2

/-- 二元函数在一点处为鞍点：该点是驻点（全微分为零）且既非局部极小也非局部极大。 -/
def IsSaddlePoint (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  DifferentiableAt ℝ f p ∧ fderiv ℝ f p = 0 ∧
    ¬ IsLocalMin f p ∧ ¬ IsLocalMax f p

end

end awesome_exams.ma127.final.y2019_spring.p2_4
