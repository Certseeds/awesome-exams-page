module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-8 的给定对象

题面：区域 $D$ 由直线 $x=2,\ y=2$ 以及坐标轴围成。二维随机变量 $(X,Y)$
在区域 $D=[0,2]\times[0,2]$ 上服从均匀分布，求 $X$ 的边缘概率密度在
$x=1$ 处的值。

答案：$1/2$。$D$ 的面积为 $4$，故联合密度为 $1/4$（在 $[0,2]^2$ 上），于是
$$f_X(1)=\int_{-\infty}^{+\infty}f(1,y)\,dy
=\int_0^2\frac14\,dy=\frac12.$$
-/

/-- 正方形 $[0,2]\times[0,2]$ 上归一化的均匀概率测度（密度 $1/4$）。 -/
noncomputable def squareMeasure28 : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 4 : ℝ) •
    (volume.restrict ((Set.Icc (0 : ℝ) 2) ×ˢ (Set.Icc (0 : ℝ) 2)))

/-- 联合概率密度函数 $f(x,y)=\frac14\mathbf 1_{[0,2]^2}(x,y)$。 -/
noncomputable def jointDensity28 (x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 then 1 / 4 else 0

/-- $X$ 的边缘概率密度 $f_X(x)=\int_{\mathbb R}f(x,y)\,dy$。 -/
noncomputable def marginalDensityX28 (x : ℝ) : ℝ :=
  ∫ y : ℝ, jointDensity28 x y ∂volume

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_8
