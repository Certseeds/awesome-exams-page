module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p3_6

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 解答题 3-6 的给定对象

题面：设随机变量 $X\sim U(0,1)$。给定 $X=x$ 时，随机变量 $Y$ 的条件密度函数为
$f_{Y\mid X}(y\mid x)=x$（$0<y<x$）。（回忆版笔误说明：该式关于 $y$ 的积分
为 $\int_0^x x\,dy=x^2\ne1$，并非概率密度；按归一化应为
$f_{Y\mid X}(y\mid x)=1/x$，即 $Y\mid X=x\sim U(0,x)$。本形式化采用 $1/x$。）
(1) 求联合密度 $f(x,y)$；
(2) 求边缘密度 $f_Y(y)$；
(3) 计算 $P\{X\le Y\}$。

答案：$f_X(x)=1$（$0<x<1$），故
$$f(x,y)=f_X(x)f_{Y\mid X}(y\mid x)
=\frac1x\quad(0<x<1,\ 0<y<x),$$
其它处为 $0$。于是当 $0<y<1$ 时
$$f_Y(y)=\int_y^1\frac1x\,dx=-\ln y=\ln\frac1y,$$
其它处为 $0$。由于联合密度的支集满足 $y<x$（即 $Y<X$ a.s.），故
$P\{X\le Y\}=0$。
-/

/-- $X\sim U(0,1)$ 的密度 $f_X(x)=\mathbf 1_{(0,1)}(x)$。 -/
noncomputable def fX36 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 1 else 0

/-- 给定 $X=x$ 时 $Y$ 的条件密度
$f_{Y\mid X}(y\mid x)=\frac1x\mathbf 1_{0<y<x}$。 -/
noncomputable def condPDF36 (y x : ℝ) : ℝ :=
  if 0 < y ∧ y < x then 1 / x else 0

/-- 联合密度 $f(x,y)=f_X(x)f_{Y\mid X}(y\mid x)$。 -/
noncomputable def jointPDF36 (x y : ℝ) : ℝ :=
  fX36 x * condPDF36 y x

/-- 由联合密度诱导的平面测度。 -/
noncomputable def jointMeasure36 : Measure (ℝ × ℝ) :=
  MeasureTheory.volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 p.1 p.2))

/-- $Y$ 的边缘密度 $f_Y(y)=\int_{\mathbb R}f(x,y)\,dx$。 -/
noncomputable def marginalY36 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF36 x y ∂volume

end

end awesome_exams.ma212.midterm.y2020_unknown.p3_6
