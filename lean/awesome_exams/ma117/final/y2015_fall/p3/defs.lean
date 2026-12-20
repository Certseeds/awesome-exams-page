module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p3

@[expose] public section

/-- 曲线 $y=2\sqrt{x}$。 -/
noncomputable def curveUpper3 (x : ℝ) : ℝ :=
  2 * Real.sqrt x

/-- 曲线 $y=2x^2$。 -/
noncomputable def curveLower3 (x : ℝ) : ℝ :=
  2 * x ^ 2

end

end awesome_exams.ma117.final.y2015_fall.p3
