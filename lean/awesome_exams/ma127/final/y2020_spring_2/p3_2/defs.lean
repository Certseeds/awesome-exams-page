module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p3_2

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）3-2 的给定对象

函数
$$z(x,y)=\ln\sqrt{x^{2}+y^{2}}+\arctan\frac{x+y}{x-y}$$
及其一阶偏导数与全微分。

定义域要求 $x\ne y$（$\arctan$ 的比值有意义）且 $x^2+y^2\ne0$
（$\ln\sqrt{x^2+y^2}$ 有意义）。
-/

/-- 函数 $z=\ln\sqrt{x^2+y^2}+\arctan\frac{x+y}{x-y}$。 -/
noncomputable def z3_2 (x y : ℝ) : ℝ :=
  Real.log (Real.sqrt (x ^ 2 + y ^ 2)) + Real.arctan ((x + y) / (x - y))

/-- $z$ 对 $x$ 的偏导数。 -/
noncomputable def partialX3_2 (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => z3_2 t y) x

/-- $z$ 对 $y$ 的偏导数。 -/
noncomputable def partialY3_2 (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => z3_2 x s) y

/-- 全微分 $dz=z_x\,dx+z_y\,dy$ 在 $(x,y)$ 处作用于 $(dx,dy)$ 的值。 -/
noncomputable def dz3_2 (x y dx dy : ℝ) : ℝ :=
  partialX3_2 x y * dx + partialY3_2 x y * dy

end

end awesome_exams.ma127.final.y2020_spring_2.p3_2
