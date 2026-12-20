module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p5

@[expose] public section

/-- 被积函数 $\sqrt{\dfrac{6-x}{x-3}}$。 -/
noncomputable def integrand5 (x : ℝ) : ℝ :=
  Real.sqrt ((6 - x) / (x - 3))

/-- 原函数
$\sqrt{(6-x)(x-3)}-3\arctan\sqrt{\dfrac{6-x}{x-3}}$。 -/
noncomputable def antideriv5 (x : ℝ) : ℝ :=
  Real.sqrt ((6 - x) * (x - 3)) -
    3 * Real.arctan (Real.sqrt ((6 - x) / (x - 3)))

end

end awesome_exams.ma117.final.y2015_fall.p5
