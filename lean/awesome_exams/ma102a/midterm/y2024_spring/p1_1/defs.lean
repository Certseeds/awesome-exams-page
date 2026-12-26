module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.Order.Algebra

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-1 题的给定对象

设 $z=e^{u}\ln v$, 其中 $u=\frac{x}{y}$, $v=x+4y$, 故 $z(x,y)=e^{x/y}\ln(x+4y)$。
自然定义域要求 $y\neq 0$ 且 $x+4y>0$。
-/

/-- 复合函数 $z(x,y)=e^{x/y}\ln(x+4y)$。 -/
noncomputable def z (p : ℝ × ℝ) : ℝ := Real.exp (p.1 / p.2) * Real.log (p.1 + 4 * p.2)

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_1
