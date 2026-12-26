module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_3

@[expose] public section

/-- 题 1-3 中的二元函数：$f(x, y) = x^2 \ln(x^2 + y^2)$（$(x,y) \neq (0,0)$），$f(0,0) = 0$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 ^ 2 * Real.log (p.1 ^ 2 + p.2 ^ 2)

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_3
