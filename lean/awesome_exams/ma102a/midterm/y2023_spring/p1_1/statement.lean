module

public import awesome_exams.ma102a.midterm.y2023_spring.p1_1.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2023_spring.p1_1

@[expose] public section

/-!
# MA102a 2023 春 期中 第 1-1 题

原题面：设 $z=x^{y}+\sin (x^{2} y)$，$x>0, y>0$，求
$\frac{\partial z}{\partial x}, \frac{\partial z}{\partial y}, dz$。

参考结果（$x>0, y>0$）：
- $\frac{\partial z}{\partial x}=y x^{y-1}+2xy\cos(x^2 y)$；
- $\frac{\partial z}{\partial y}=x^{y}\ln x+x^{2}\cos(x^2 y)$；
- $dz=\bigl(y x^{y-1}+2xy\cos(x^2 y)\bigr)\,dx
  +\bigl(x^{y}\ln x+x^{2}\cos(x^2 y)\bigr)\,dy$。

命题断言两个偏导数分别等于上述表达式，二者合取即给出全微分 $dz$ 的两个系数分量。
-/

/-- 第 1-1 题：在 $x>0, y>0$ 下
$z_x=y x^{y-1}+2xy\cos(x^2y)$，$z_y=x^y\ln x+x^2\cos(x^2y)$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    HasDerivAt (fun u : ℝ => z (u, y))
        (y * x ^ (y - 1) + 2 * x * y * Real.cos (x ^ 2 * y)) x ∧
      HasDerivAt (fun v : ℝ => z (x, v))
        (x ^ y * Real.log x + x ^ 2 * Real.cos (x ^ 2 * y)) y

end

end awesome_exams.ma102a.midterm.y2023_spring.p1_1
