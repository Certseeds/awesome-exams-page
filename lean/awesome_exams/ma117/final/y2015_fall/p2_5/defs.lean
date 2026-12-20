module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2015_fall.p2_5

@[expose] public section

/-- 函数 $f(x)=\ln(1+x^2)$。 -/
noncomputable def fun25 (x : ℝ) : ℝ :=
  Real.log (1 + x ^ 2)

end

end awesome_exams.ma117.final.y2015_fall.p2_5
