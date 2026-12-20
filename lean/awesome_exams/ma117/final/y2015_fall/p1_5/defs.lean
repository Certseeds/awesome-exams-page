module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p1_5

@[expose] public section

/-- 函数 $y=x^2 e^{-x}$。 -/
noncomputable def curve15 (x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-x)

end

end awesome_exams.ma117.final.y2015_fall.p1_5
