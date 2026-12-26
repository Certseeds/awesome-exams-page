module

public import awesome_exams.ma102a.midterm.y2024_spring.p1_1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Positivity.Finset

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# MA102a 2024 春 期中 第 1-1 题

题面：

设 $z=e^{u}\ln v, u=\frac{x}{y}, v=x+4y$, 求 $\frac{\partial z}{\partial x}$ 和
$\frac{\partial z}{\partial y}$；

参考结果：
$\frac{\partial z}{\partial x}
  =e^{x/y}\left(\frac{1}{y}\ln(x+4y)+\frac{1}{x+4y}\right)$,
$\frac{\partial z}{\partial y}
  =e^{x/y}\left(-\frac{x}{y^{2}}\ln(x+4y)+\frac{4}{x+4y}\right)$。
-/

/-- 1-1：在 $y\neq 0$ 且 $x+4y>0$ 处，两个一阶偏导数存在且等于参考表达式。 -/
abbrev p1_1_stmt : Prop :=
  ∀ x y : ℝ, y ≠ 0 → 0 < x + 4 * y →
    HasDerivAt (fun u : ℝ => z (u, y))
      (Real.exp (x / y) * (1 / y * Real.log (x + 4 * y) + 1 / (x + 4 * y))) x ∧
    HasDerivAt (fun v : ℝ => z (x, v))
      (Real.exp (x / y) * (-(x / y ^ 2) * Real.log (x + 4 * y) + 4 / (x + 4 * y))) y

end

end awesome_exams.ma102a.midterm.y2024_spring.p1_1
