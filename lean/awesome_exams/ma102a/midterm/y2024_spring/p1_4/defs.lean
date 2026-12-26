module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_4

@[expose] public section

/-- 椭圆曲线 $x=a\cos t, y=b\sin t, z=0$ 的曲率
$\kappa(t)=\frac{ab}{(a^2\sin^2 t+b^2\cos^2 t)^{3/2}}$。
分母写作 $(\sqrt{a^2\sin^2 t+b^2\cos^2 t})^3$，即 $(a^2\sin^2 t+b^2\cos^2 t)^{3/2}$。 -/
noncomputable def curv (a b t : ℝ) : ℝ :=
  a * b / (Real.sqrt (a ^ 2 * Real.sin t ^ 2 + b ^ 2 * Real.cos t ^ 2)) ^ 3

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_4
