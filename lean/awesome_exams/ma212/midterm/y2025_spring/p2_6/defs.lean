module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-6 的给定对象

原题面：设 $(X,Y)$ 的联合密度为
$f_{X,Y}(x,y)=6e^{-x}e^{-2y}$（$0<x<y<+\infty$）。求给定 $X=x$ 时 $Y$ 的
条件密度 $f_{Y\mid X}(y\mid x)$（$y>x$）。

独立核算与答案：对 $x>0$，
$$f_X(x)=\int_x^\infty 6e^{-x}e^{-2y}\,dy
=6e^{-x}\cdot\frac12 e^{-2x}=3e^{-3x}.$$
因此对 $y>x>0$，
$$f_{Y\mid X}(y\mid x)=\frac{6e^{-x}e^{-2y}}{3e^{-3x}}
=2e^{-2(y-x)},$$
其他 $y$ 处为 $0$。另外
$\int_0^\infty\int_x^\infty 6e^{-x}e^{-2y}\,dy\,dx
=\int_0^\infty 3e^{-3x}\,dx=1$，
故整体确为联合概率密度。

建模约定：`jointMeasure26` 为联合密度的 `withDensity` 测度；
`marginalX26` 为按 $y$ 积分得到的 $X$ 边缘密度；
`condDensityYX26` 为联合密度除以边缘密度的条件密度。
-/

/-- 联合密度 $f(x,y)=6e^{-x}e^{-2y}\mathbf 1_{0<x<y}$。 -/
noncomputable def jointPDF26 (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < y then
    6 * Real.exp (-x) * Real.exp (-(2 * y))
  else 0

/-- 由联合密度诱导的平面概率测度。 -/
noncomputable def jointMeasure26 : Measure (ℝ × ℝ) :=
  volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF26 p.1 p.2))

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R} f(x,y)\,dy$。 -/
noncomputable def marginalX26 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF26 x y ∂volume

/-- 条件密度 $f_{Y\mid X}(y\mid x)=f(x,y)/f_X(x)$。 -/
noncomputable def condDensityYX26 (y x : ℝ) : ℝ :=
  jointPDF26 x y / marginalX26 x

end

end awesome_exams.ma212.midterm.y2025_spring.p2_6
