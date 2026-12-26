module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_1

@[expose] public section

/-- 函数 $z(x,y)=x^y+\sin(x^2 y)$，其中 $x^y$ 为实幂 `Real.rpow`。 -/
noncomputable def z (p : ℝ × ℝ) : ℝ :=
  p.1 ^ p.2 + Real.sin (p.1 ^ 2 * p.2)

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_1
