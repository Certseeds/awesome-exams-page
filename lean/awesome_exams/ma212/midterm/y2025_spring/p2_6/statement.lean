module

public import awesome_exams.ma212.midterm.y2025_spring.p2_6.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-6

原题面：$(X,Y)$ 的联合密度为 $f(x,y)=6e^{-x}e^{-2y}$（$0<x<y$）。
求 $f_{Y\mid X}(y\mid x)$（$y>x$）。

独立核算与答案：$f_X(x)=3e^{-3x}$（$x>0$），故
$f_{Y\mid X}(y\mid x)=2e^{-2(y-x)}$（$y>x>0$），其他处为 $0$。
-/

/-- 填空题 2-6：联合密度归一化为概率测度，边缘密度为
$3e^{-3x}\mathbf 1_{x>0}$，条件密度为
$2e^{-2(y-x)}\mathbf 1_{y>x>0}$。 -/
abbrev p2_6_stmt : Prop :=
  IsProbabilityMeasure jointMeasure26 ∧
  (∀ x : ℝ, marginalX26 x =
    if 0 < x then 3 * Real.exp (-(3 * x)) else 0) ∧
  (∀ x y : ℝ, 0 < x →
    condDensityYX26 y x =
      if x < y then 2 * Real.exp (-(2 * (y - x))) else 0)

end

end awesome_exams.ma212.midterm.y2025_spring.p2_6
