module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p8

@[expose] public section

open MeasureTheory

/-!
# 2019 秋 MA117 期中 第八大题

题面：求第一象限内由左边界 $y$ 轴（$x=0$）、下边界曲线 $x=2\sqrt{y}$、
左上边界曲线 $x=(y-1)^2$、右上边界直线 $x=3-y$ 围成的区域面积。

边界交点与上下曲线分析：
- $y = x^2/4$（即 $x=2\sqrt y$）过 $(0,0)$，与 $x=3-y$ 交于 $(2,1)$；
- 曲线 $x=(y-1)^2$ 在第一象限相关段为**上支** $y=1+\sqrt{x}$，与 $y$ 轴交于 $(0,1)$，
  与直线 $x=3-y$ 交于 $(1,2)$（另一交点 $y=-1$ 不在第一象限）；
- 因此对 $x\in[0,1]$，上边界为 $1+\sqrt{x}$；对 $x\in[1,2]$，上边界为 $3-x$；
  下边界均为 $x^2/4$。区域四个顶点为 $(0,0),(0,1),(1,2),(2,1)$。

面积核算：
$$\int_0^1\left(1+\sqrt{x}-\frac{x^2}{4}\right)dx
+\int_1^2\left(3-x-\frac{x^2}{4}\right)dx
=\frac{19}{12}+\frac{11}{12}=\frac52.$$
-/

/-- 题面所围成的平面区域 `region8`（第一坐标为 `x`，第二坐标为 `y`）。 -/
noncomputable def region8 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.1 ^ 2 / 4 ≤ p.2 ∧
      p.2 ≤ (if p.1 ≤ 1 then 1 + Real.sqrt p.1 else 3 - p.1)}

/-- 第 8 题命题：平面区域 `region8` 的二维 Lebesgue 面积测度为 `5/2`。 -/
abbrev p8_stmt : Prop :=
  MeasureTheory.volume region8 = ENNReal.ofReal (5 / 2)

end

end awesome_exams.ma117.midterm.y2019_fall.p8
