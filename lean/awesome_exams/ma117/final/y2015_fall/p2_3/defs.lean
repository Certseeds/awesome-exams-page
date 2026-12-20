module

public import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_3

@[expose] public section

/-- 曲线 $y=\dfrac{1+x}{1-e^{-x}}$。 -/
noncomputable def curve23 (x : ℝ) : ℝ :=
  (1 + x) / (1 - Real.exp (-x))

end

end awesome_exams.ma117.final.y2015_fall.p2_3
