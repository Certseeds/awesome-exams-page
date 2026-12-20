module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_4

@[expose] public section

/-- 被积函数 $\dfrac{\sin x}{\cos^3 x}$。 -/
noncomputable def integrand24 (x : ℝ) : ℝ :=
  Real.sin x / Real.cos x ^ 3

/-- 所给原函数 $\dfrac{1}{2\cos^2 x}$。 -/
noncomputable def antideriv24 (x : ℝ) : ℝ :=
  1 / (2 * Real.cos x ^ 2)

end

end awesome_exams.ma117.final.y2015_fall.p2_4
