module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-5 的给定对象

题面：设二维随机变量 $(X,Y)$ 的联合密度为
$$f(x,y)=\begin{cases}2(x+y),&0<x<1,\ 0<y<x,\\0,&\text{其它}.\end{cases}$$
(1) 求边缘密度 $f_Y(y)$；
(2) 说明 $X$ 与 $Y$ 是否独立并解释。

答案：
(1) 当 $0<y<1$ 时 $x$ 的范围为 $y<x<1$，故
$$f_Y(y)=\int_y^1 2(x+y)\,dx
=\left[x^2+2xy\right]_{x=y}^{x=1}
=1+2y-3y^2,$$
其它处为 $0$。
(2) 当 $0<x<1$ 时
$$f_X(x)=\int_0^x 2(x+y)\,dy=3x^2,$$
其它处为 $0$。在 $(x,y)=(1/2,1/4)$ 处，
联合密度 $f(1/2,1/4)=3/2$，而
$f_X(1/2)f_Y(1/4)=\frac34\cdot\frac{21}{16}=\frac{63}{64}\ne\frac32$，
故联合密度不等于边缘密度之积，$X,Y$ 不独立。
-/

/-- 联合密度函数 $f(x,y)=2(x+y)$（$0<x<1,\ 0<y<x$），其它为 $0$。 -/
noncomputable def jointPDF35 (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ 0 < y ∧ y < x then 2 * (x + y) else 0

/-- 由联合密度诱导的平面测度。 -/
noncomputable def jointMeasure35 : Measure (ℝ × ℝ) :=
  MeasureTheory.volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF35 p.1 p.2))

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R}f(x,y)\,dy$。 -/
noncomputable def marginalX35 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF35 x y ∂volume

/-- $Y$ 的边缘密度 $f_Y(y)=\int_{\mathbb R}f(x,y)\,dx$。 -/
noncomputable def marginalY35 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF35 x y ∂volume

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_5
