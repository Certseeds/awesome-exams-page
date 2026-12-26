module

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_4

@[expose] public section

/-- 题 1-4 中的三元函数 $u(x, y, z) = \frac{z}{x^2 + y^2}$，
其中 `p.1` 为 $x$、`p.2.1` 为 $y$、`p.2.2` 为 $z$。 -/
noncomputable def u (p : ℝ × ℝ × ℝ) : ℝ :=
  p.2.2 / (p.1 ^ 2 + p.2.1 ^ 2)

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_4
