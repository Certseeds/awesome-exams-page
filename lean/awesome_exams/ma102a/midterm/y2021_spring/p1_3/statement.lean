module

public import awesome_exams.ma102a.midterm.y2021_spring.p1_3.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p1_3

@[expose] public section

/-- 题 1-3：求 $f(x, y) = x^2 \ln(x^2+y^2)$（$(x,y) \neq (0,0)$，$f(0,0)=0$）的偏导数
$\frac{\partial f}{\partial x}$ 与 $\frac{\partial f}{\partial y}$。

对一切 $(x, y) \in \mathbb{R}^2$，两个一阶偏导数均存在（`HasDerivAt`）且：
- 当 $(x, y) \neq (0, 0)$ 时，$f_x = 2x\ln(x^2+y^2) + \frac{2x^3}{x^2+y^2}$，
  $f_y = \frac{2x^2 y}{x^2+y^2}$；
- 当 $(x, y) = (0, 0)$ 时，$f_x = f_y = 0$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ x y : ℝ,
    HasDerivAt (fun u : ℝ => f (u, y))
        (if (x, y) = (0, 0) then 0
         else 2 * x * Real.log (x ^ 2 + y ^ 2) + 2 * x ^ 3 / (x ^ 2 + y ^ 2)) x ∧
      HasDerivAt (fun v : ℝ => f (x, v))
        (if (x, y) = (0, 0) then 0 else 2 * x ^ 2 * y / (x ^ 2 + y ^ 2)) y

end

end awesome_exams.ma102a.midterm.y2021_spring.p1_3
