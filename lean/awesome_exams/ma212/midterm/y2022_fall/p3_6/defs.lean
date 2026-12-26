module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-6 的给定对象

原题面：$(X,Y)$ 的联合密度为
$$f(x,y)=\begin{cases}Ae^{-(x+2y)},&0<y<x,\\0,&\text{其它}.\end{cases}$$
(1) 求常数 $A$；(2) 求条件密度 $f_{Y\mid X}(y\mid x)$；
(3) 求条件分布函数 $F_{X\mid Y}(x\mid y)$；
(4) $X$ 与 $Y$ 是否独立？说明理由。

独立核算与答案：
(1)
$$\int_0^\infty\!\!\int_0^x A e^{-(x+2y)}\,dy\,dx
=A\int_0^\infty e^{-x}\frac{1-e^{-2x}}2\,dx
=\frac A2\left(1-\frac13\right)=\frac A3,$$
故 $A=3$。
(2) 对 $x>0$，
$$f_X(x)=\int_0^x 3e^{-(x+2y)}\,dy
=\frac32 e^{-x}(1-e^{-2x}),$$
故 $0<y<x$ 时
$$f_{Y\mid X}(y\mid x)
=\frac{3e^{-(x+2y)}}{\frac32e^{-x}(1-e^{-2x})}
=\frac{2e^{-2y}}{1-e^{-2x}},$$
其它 $y$ 处为 $0$。
(3) 对 $y>0$，
$$f_Y(y)=\int_y^\infty 3e^{-(x+2y)}\,dx=3e^{-3y},$$
故 $f_{X\mid Y}(x\mid y)=e^{-(x-y)}$（$x>y$）。于是
$$F_{X\mid Y}(x\mid y)=
\begin{cases}
1-e^{-(x-y)},&x>y,\\
0,&x\le y.
\end{cases}$$
(4) 联合密度不等于边缘密度之积（支撑 $0<y<x$ 非矩形，
且存在点使 $f\ne f_Xf_Y$），故 $X,Y$ 不独立；等价地，
坐标投影不独立。

建模约定：`jointPDF36 A` 与 `jointMeasure36 A` 为给定密度族；
取领一化点 $A=3$ 后定义边缘密度 `marginalX36`、`marginalY36`、
条件密度 `condDensityYX36`、`condDensityXY36`，
并由条件密度积分定义条件分布函数 `condCDFXY36`。
-/

/-- 联合密度 $Ae^{-(x+2y)}$（$0<y<x$），其它为 $0$。 -/
noncomputable def jointPDF36 (A x y : ℝ) : ℝ :=
  if 0 < y ∧ y < x then A * Real.exp (-(x + 2 * y)) else 0

/-- 由 `jointPDF36 A` 诱导的平面测度。 -/
noncomputable def jointMeasure36 (A : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 A p.1 p.2))

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R} f(x,y)\,dy$（$A=3$）。 -/
noncomputable def marginalX36 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF36 3 x y ∂volume

/-- $Y$ 的边缘密度 $f_Y(y)=\int_{\mathbb R} f(x,y)\,dx$（$A=3$）。 -/
noncomputable def marginalY36 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF36 3 x y ∂volume

/-- 条件密度 $f_{Y\mid X}(y\mid x)=f(x,y)/f_X(x)$。 -/
noncomputable def condDensityYX36 (y x : ℝ) : ℝ :=
  jointPDF36 3 x y / marginalX36 x

/-- 条件密度 $f_{X\mid Y}(x\mid y)=f(x,y)/f_Y(y)$。 -/
noncomputable def condDensityXY36 (x y : ℝ) : ℝ :=
  jointPDF36 3 x y / marginalY36 y

/-- 条件分布函数
$F_{X\mid Y}(x\mid y)=\int_y^x f_{X\mid Y}(t\mid y)\,dt$
（区间在 $x\le y$ 时为空）。 -/
noncomputable def condCDFXY36 (x y : ℝ) : ℝ :=
  ∫ t in Set.Ioc y x, condDensityXY36 t y ∂volume

end

end awesome_exams.ma212.midterm.y2022_fall.p3_6
