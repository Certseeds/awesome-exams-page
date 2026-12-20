module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p8

@[expose] public section

/-- 被积函数 $\arctan(e^x)\,e^{2x}$。 -/
noncomputable def integrand8 (x : ℝ) : ℝ :=
  Real.arctan (Real.exp x) * Real.exp (2 * x)

/-- 原函数
$\dfrac12(e^{2x}+1)\arctan(e^x)-\dfrac12 e^x$。 -/
noncomputable def antideriv8 (x : ℝ) : ℝ :=
  ((Real.exp (2 * x) + 1) / 2) * Real.arctan (Real.exp x) -
    Real.exp x / 2

end

end awesome_exams.ma117.final.y2015_fall.p8
