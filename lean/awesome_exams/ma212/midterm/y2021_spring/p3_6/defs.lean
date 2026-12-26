module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-6 的给定对象

原题面：设二维随机变量 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}k e^{-(x+y)},&0<x<1,\ 0<y<\infty,\\0,&\text{其它}.\end{cases}$$
(a) 求常数 $k$；(b) 求边缘密度 $f_X(x),f_Y(y)$；
(c) 求 $Z=\max\{X,Y\}$ 的分布函数。

独立核算与答案：
(a) 归一化给
$$1=\int_0^1\!\!\int_0^\infty k e^{-(x+y)}\,dy\,dx
=k(1-e^{-1}),$$
故 $k=\dfrac1{1-e^{-1}}$。

(b) 对 $0<x<1$，
$f_X(x)=\int_0^\infty k e^{-(x+y)}\,dy=\dfrac{e^{-x}}{1-e^{-1}}$，
其它为 $0$；对 $y>0$，
$f_Y(y)=\int_0^1 k e^{-(x+y)}\,dx=e^{-y}$，其它为 $0$。

(c) 联合密度可分解为 $f(x,y)=f_X(x)f_Y(y)$，故 $X,Y$ 独立，
$F_Z(u)=F_X(u)F_Y(u)$。其中
$$F_X(u)=\begin{cases}0,&u<0,\\
\dfrac{1-e^{-u}}{1-e^{-1}},&0\le u<1,\\1,&u\ge1,\end{cases}
\quad
F_Y(u)=\begin{cases}0,&u<0,\\1-e^{-u},&u\ge0,\end{cases}$$
于是
$$F_Z(u)=\begin{cases}0,&u<0,\\
\dfrac{(1-e^{-u})^2}{1-e^{-1}},&0\le u<1,\\
1-e^{-u},&u\ge1.\end{cases}$$

建模约定：`jointMeasure36 k` 为密度 $k e^{-(x+y)}\mathbf 1_{0<x<1,\,0<y}$；
`marginalX36`、`marginalY36` 分别是按联合密度对另一变量积分得到的边缘密度；
`maxLaw36` 为 $\max\{X,Y\}$ 的推前分布测度。
-/

/-- 归一化常数 $k=1/(1-e^{-1})$。 -/
noncomputable def kValue36 : ℝ :=
  1 / (1 - Real.exp (-1))

/-- 联合密度 $f(x,y)=k e^{-(x+y)}\mathbf 1_{0<x<1,\,0<y}$。 -/
noncomputable def jointPDF36 (k x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ 0 < y then k * Real.exp (-(x + y)) else 0

/-- 由联合密度诱导的平面测度。 -/
noncomputable def jointMeasure36 (k : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF36 k p.1 p.2))

/-- $X$ 的边缘密度（题面答案分段形式）。 -/
noncomputable def fX36 (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then Real.exp (-x) / (1 - Real.exp (-1)) else 0

/-- $Y$ 的边缘密度（题面答案分段形式）。 -/
noncomputable def fY36 (y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-y) else 0

/-- 按联合密度积分得到的 $X$ 边缘密度。 -/
noncomputable def marginalX36 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointPDF36 kValue36 x y ∂volume

/-- 按联合密度积分得到的 $Y$ 边缘密度。 -/
noncomputable def marginalY36 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointPDF36 kValue36 x y ∂volume

/-- $Z=\max\{X,Y\}$ 的分布测度（推前测度）。 -/
noncomputable def maxLaw36 : Measure ℝ :=
  (jointMeasure36 kValue36).map (fun p : ℝ × ℝ => max p.1 p.2)

/-- $Z=\max\{X,Y\}$ 的分布函数（题面答案分段形式）。 -/
noncomputable def cdfZ36 (u : ℝ) : ℝ :=
  if u < 0 then 0
  else if u < 1 then
    (1 - Real.exp (-u)) ^ 2 / (1 - Real.exp (-1))
  else 1 - Real.exp (-u)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_6
