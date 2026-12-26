module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_5

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-5 的给定对象

原题面：设 $X,Y$ 的联合密度函数为
$$f(x,y)=\begin{cases}1,&|x|<y,\ 0<y<1,\\0,&\text{其它}.\end{cases}$$
(1) 求边缘密度 $f_X(x)$ 与 $f_Y(y)$；
(2) $X,Y$ 是否独立？
(3) 求条件密度 $f_{X\mid Y}(x\mid y)$ 与 $f_{Y\mid X}(y\mid x)$。

独立核算与答案：支撑区域 $D=\{(x,y):|x|<y<1\}$ 的面积为
$\int_0^1 2y\,dy=1$，故 $f$ 确为联合密度。
(1) 对 $0<y<1$，
$$f_Y(y)=\int_{-y}^{y}1\,dx=2y;$$
对 $|x|<1$，
$$f_X(x)=\int_{|x|}^{1}1\,dy=1-|x|;$$
其余处均为 $0$。
(2) 不独立。例如 $(x,y)=(0,1/4)$ 处联合密度为 $1$，
而 $f_X(0)f_Y(1/4)=1\cdot\frac12=\frac12\ne1$。
(3) 在 $|x|<y<1$ 内，
$$f_{X\mid Y}(x\mid y)=\frac{f(x,y)}{f_Y(y)}=\frac{1}{2y},$$
$$f_{Y\mid X}(y\mid x)=\frac{f(x,y)}{f_X(x)}
=\frac{1}{1-|x|}.$$

建模说明：`joint35` 为区域 $D$ 上限制的 Lebesgue 概率测度（总面积 $1$）；
`jointDensity35` 为其密度；`marginalX35`、`marginalY35` 为对另一变量
积分得到的边缘密度；`condDensityXY35`、`condDensityYX35` 为边缘密度
归一化的条件密度。区域边界测度为零，开闭不影响。
-/

/-- 联合密度支撑区域 $D=\{(x,y):|x|<y<1\}$。 -/
noncomputable def region35 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| < p.2 ∧ p.2 < 1}

/-- $D$ 上的联合概率测度（面积恰为 $1$）。 -/
noncomputable def joint35 : Measure (ℝ × ℝ) :=
  volume.restrict region35

/-- 联合密度 $f(x,y)=\mathbf 1_{\{|x|<y<1\}}(x,y)$。 -/
noncomputable def jointDensity35 (x y : ℝ) : ℝ :=
  if |x| < y ∧ y < 1 then 1 else 0

/-- $Y$ 的边缘密度 $f_Y(y)=\int_{\mathbb R}f(x,y)\,dx$。 -/
noncomputable def marginalY35 (y : ℝ) : ℝ :=
  ∫ x : ℝ, jointDensity35 x y ∂volume

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R}f(x,y)\,dy$。 -/
noncomputable def marginalX35 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointDensity35 x y ∂volume

/-- 条件密度 $f_{X\mid Y}(x\mid y)=f(x,y)/f_Y(y)$。 -/
noncomputable def condDensityXY35 (x y : ℝ) : ℝ :=
  jointDensity35 x y / marginalY35 y

/-- 条件密度 $f_{Y\mid X}(y\mid x)=f(x,y)/f_X(x)$。 -/
noncomputable def condDensityYX35 (y x : ℝ) : ℝ :=
  jointDensity35 x y / marginalX35 x

end

end awesome_exams.ma212.midterm.y2023_fall.p3_5
