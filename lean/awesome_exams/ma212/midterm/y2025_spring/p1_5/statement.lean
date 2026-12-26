module

public import awesome_exams.ma212.midterm.y2025_spring.p1_5.defs

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-5

原题面：给定联合密度
$$f(x,y)=\begin{cases}e^{-y},&0<x<y<\infty,\\0,&\text{其他}.\end{cases}$$
判断下列哪个正确：
(A) $f(3,2)=e^{-2}$；
(B) $f_X(x)f_Y(y)=f(x,y)$；
(C) $f_{Y\mid X}(y\mid x)=e^{-(y-x)}$（$y>x>0$），其他为 $0$；
(D) $f_X(x)=xe^{-x}$（$x>0$），其他为 $0$。

独立核算与答案：$f_X(x)=\int_x^\infty e^{-y}\,dy=e^{-x}$（$x>0$），
$f_Y(y)=y e^{-y}$（$y>0$），二者之积不等于 $f(x,y)$；且
$f_{Y\mid X}(y\mid x)=e^{-y}/e^{-x}=e^{-(y-x)}$（$y>x>0$）。
另外 $f(3,2)=0$。故正确选项为 (C)。
-/

/-- 选择题 1-5（选项 (C)）：联合密度归一化、$X$ 边缘密度为
$e^{-x}\mathbf 1_{x>0}$，且条件密度为 $e^{-(y-x)}$（$y>x>0$）。 -/
abbrev p1_5_stmt : Prop :=
  IsProbabilityMeasure jointMeasure15 ∧
  (∀ x : ℝ, marginalX15 x =
    if 0 < x then Real.exp (-x) else 0) ∧
  (∀ x y : ℝ, 0 < x →
    condDensityYX15 y x =
      if x < y then Real.exp (-(y - x)) else 0)

end

end awesome_exams.ma212.midterm.y2025_spring.p1_5
