module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p7

@[expose] public section

/-- 第七题考察的二元函数：$f(x,y)=\sin(xy)$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  Real.sin (p.1 * p.2)

/-- 区域 $D_a=\{(x,y)\in\mathbb{R}^2\mid x^2+y^2<a\}$。 -/
def Da (a : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < a}

end

end awesome_exams.ma102a.midterm.y2021_spring.p7
