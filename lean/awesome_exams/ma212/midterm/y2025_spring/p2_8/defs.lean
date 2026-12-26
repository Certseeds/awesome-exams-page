module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-8 的给定对象

原题面：设 $(X,Y)$ 的联合密度函数为
$$f(x,y)=\begin{cases}k,&0<x^2<y<x<1,\\0,&\text{其他}.\end{cases}$$
求常数 $k$。

独立核算与答案：积分区域为
$D=\{(x,y):0<x<1,\ x^2<y<x\}$。其面积为
$$\iint_D dx\,dy
=\int_0^1(x-x^2)\,dx
=\left[\frac{x^2}{2}-\frac{x^3}{3}\right]_0^1
=\frac12-\frac13=\frac16.$$
归一化要求 $k\cdot\frac16=1$，故 $k=6$。

建模约定：`jointPDF28 k` 是密度 $k$（在区域 $D$ 上）的表达式，
`jointMeasure28 k` 是其关于 Lebesgue 测度的 `withDensity` 测度。
-/

/-- 联合密度 $f(x,y)=k\mathbf 1_{\{0<x<1,\ x^2<y<x\}}$。 -/
noncomputable def jointPDF28 (k x y : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 ∧ x ^ 2 < y ∧ y < x then k else 0

/-- 由候选密度 `jointPDF28 k` 诱导的平面测度。 -/
noncomputable def jointMeasure28 (k : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity
    (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF28 k p.1 p.2))

end

end awesome_exams.ma212.midterm.y2025_spring.p2_8
