module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-5 的给定对象

原题面：给定联合密度函数
$$f(x,y)=\begin{cases}e^{-y},&0<x<y<\infty,\\0,&\text{其他}.\end{cases}$$
以下哪一项是正确的？
(A) $f(3,2)=e^{-2}$；
(B) $f_X(x)f_Y(y)=f(x,y)$；
(C) $f_{Y\mid X}(y\mid x)=\begin{cases}e^{-(y-x)},&y>x>0,\\0,&\text{其他};\end{cases}$
(D) $f_X(x)=\begin{cases}xe^{-x},&x>0,\\0,&\text{其他}.\end{cases}$

独立核算与答案：联合密度的支集为 $0<x<y$，故
$f(3,2)=0\ne e^{-2}$，(A) 错。
对 $x>0$，
$$f_X(x)=\int_x^\infty e^{-y}\,dy=e^{-x},$$
故 (D) 中的 $xe^{-x}$ 错误；对 $y>0$，
$$f_Y(y)=\int_0^y e^{-y}\,dx=y e^{-y},$$
从而 $f_X(x)f_Y(y)=y e^{-(x+y)}\ne e^{-y}$，(B) 错。
条件密度为
$$f_{Y\mid X}(y\mid x)=\frac{f(x,y)}{f_X(x)}
=\frac{e^{-y}}{e^{-x}}=e^{-(y-x)}\quad(y>x>0),$$
其他情况为 $0$，故 (C) 正确。

建模约定：`jointMeasure15` 为联合密度关于 Lebesgue 测度的
`withDensity` 测度；`marginalX15` 为按 $y$ 积分得到的 $X$ 边缘密度，
`condDensityYX15` 为联合密度除以边缘密度的条件密度。
-/

/-- 联合密度 $f(x,y)=e^{-y}\mathbf 1_{0<x<y}$。 -/
noncomputable def jointPDF15 (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < y then Real.exp (-y) else 0

/-- 由联合密度诱导的平面概率测度。 -/
noncomputable def jointMeasure15 : Measure (ℝ × ℝ) :=
  volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF15 p.1 p.2))

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R}f(x,y)\,dy$。 -/
noncomputable def marginalX15 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF15 x y ∂volume

/-- 条件密度 $f_{Y\mid X}(y\mid x)=f(x,y)/f_X(x)$。 -/
noncomputable def condDensityYX15 (y x : ℝ) : ℝ :=
  jointPDF15 x y / marginalX15 x

end

end awesome_exams.ma212.midterm.y2025_spring.p1_5
