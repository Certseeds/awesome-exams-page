module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma203a.final.y2022_fall_b.p4

@[expose] public section

/-- 被积函数 $g(x) = \frac{\sqrt{\arcsin x}}{\arctan x}$。 -/
noncomputable def g (x : ℝ) : ℝ :=
  Real.sqrt (Real.arcsin x) / Real.arctan x

end

end awesome_exams.ma203a.final.y2022_fall_b.p4
