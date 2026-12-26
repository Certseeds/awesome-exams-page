module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_9

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-9 的给定对象

原题面：平面区域 $D$ 由曲线 $y=1/x$ 及直线 $y=0$、$x=1$、
$x=e^2$ 围成，二维随机变量 $(X,Y)$ 在 $D$ 上服从均匀分布。
求条件密度 $f_{Y\mid X}(0.25\mid2)$。

独立核算与答案：区域
$$D=\{(x,y):1<x<e^2,\ 0<y<1/x\}.$$
其面积为
$$\iint_D dx\,dy=\int_1^{e^2}\frac{1}{x}\,dx
=\ln(e^2)-\ln1=2,$$
故均匀分布的联合密度为 $f(x,y)=1/2$（在 $D$ 上），其它为 $0$。
固定 $x=2\in(1,e^2)$，
$$f_X(2)=\int_0^{1/2}\frac12\,dy=\frac14,$$
且 $f(2,0.25)=1/2$，因此
$$f_{Y\mid X}(0.25\mid2)
=\frac{f(2,0.25)}{f_X(2)}
=\frac{1/2}{1/4}=2.$$
一般地，对 $x\in(1,e^2)$，$f_X(x)=1/(2x)$，故
$f_{Y\mid X}(y\mid x)=x$（$0<y<1/x$）。

建模约定：`uniformD29` 为 $D$ 上密度 $1/2$ 的归一化均匀测度；
`marginalDensityX29`、`condDensityYGivenX29` 分别为按联合密度
积分得到的边缘密度与条件密度 $f(x,y)/f_X(x)$。
-/

/-- 区域 $D=\{(x,y):1<x<e^2,\ 0<y<1/x\}$。 -/
noncomputable def region29 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < Real.exp 2 ∧ 0 < p.2 ∧ p.2 < 1 / p.1}

/-- $D$ 上的归一化均匀概率测度（面积 $2$，密度 $1/2$）。 -/
noncomputable def uniformD29 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal ((1 : ℝ) / 2) • volume.restrict region29

/-- 联合概率密度 $f(x,y)=\frac12\mathbf 1_D(x,y)$。 -/
noncomputable def jointDensity29 (x y : ℝ) : ℝ :=
  if 1 < x ∧ x < Real.exp 2 ∧ 0 < y ∧ y < 1 / x then (1 : ℝ) / 2 else 0

/-- $X$ 的边缘密度 $f_X(x)=\int_{\mathbb R} f(x,y)\,dy$。 -/
noncomputable def marginalDensityX29 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointDensity29 x y ∂volume

/-- 条件密度 $f_{Y\mid X}(y\mid x)=f(x,y)/f_X(x)$。 -/
noncomputable def condDensityYGivenX29 (y x : ℝ) : ℝ :=
  jointDensity29 x y / marginalDensityX29 x

end

end awesome_exams.ma212.midterm.y2022_fall.p2_9
