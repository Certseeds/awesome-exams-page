module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p6

@[expose] public section

/-- 被积函数 $\dfrac{x}{x^4+2x^2+5}$。 -/
noncomputable def integrand6 (x : ℝ) : ℝ :=
  x / (x ^ 4 + 2 * x ^ 2 + 5)

/-- 原函数 $\dfrac14\arctan\dfrac{x^2+1}{2}$。 -/
noncomputable def antideriv6 (x : ℝ) : ℝ :=
  (1 / 4) * Real.arctan ((x ^ 2 + 1) / 2)

end

end awesome_exams.ma117.final.y2015_fall.p6
