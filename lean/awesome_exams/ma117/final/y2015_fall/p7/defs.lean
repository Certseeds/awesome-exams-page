module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p7

@[expose] public section

/-- 第 7 题隐函数方程
$\arctan\dfrac yx=\ln\sqrt{x^2+y^2}$（要求 $x\ne0$）。 -/
noncomputable def rel7 (x y : ℝ) : Prop :=
  x ≠ 0 ∧ Real.arctan (y / x) = Real.log (Real.sqrt (x ^ 2 + y ^ 2))

end

end awesome_exams.ma117.final.y2015_fall.p7
