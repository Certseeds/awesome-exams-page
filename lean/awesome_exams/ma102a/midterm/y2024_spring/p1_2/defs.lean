module

import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Algebra

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-2 题的给定对象

函数 $f(x,y)=\sqrt{1-x^{2}}+\sqrt{y^{2}-1}$。
-/

/-- 二元函数 $f(x,y)=\sqrt{1-x^{2}}+\sqrt{y^{2}-1}$。 -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 - p.1 ^ 2) + Real.sqrt (p.2 ^ 2 - 1)

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_2
