module

public import awesome_exams.ma117.final.y2020_fall.p3.defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p3

open MeasureTheory

@[expose] public section

/-!
# MA117 2020 秋 期末 第 3 题（计算题）

原题面：区域 $D$ 由曲线 $y=\ln\sqrt{x-1}$、直线 $x=5$ 与 $x$ 轴围成。
- 3-1：求区域 $D$ 的面积；
- 3-2：求区域 $D$ 绕直线 $x=5$ 旋转所得旋转体的体积。

形式化约定与答案：
- 3-1：$D$ 的上边界为 $y=\ln\sqrt{x-1}$，$x$ 从 $2$ 到 $5$，面积写成
  $\int_2^5\ln\sqrt{x-1}\,dx=4\ln2-\frac32$；
- 3-2：绕竖直直线 $x=5$ 旋转，水平截面为圆心在 $x=5$ 的圆盘，半径
  $5-x=5-(1+e^{2y})=4-e^{2y}$（因 $y=\frac12\ln(x-1)\iff x=1+e^{2y}$），
  $y\in[0,\ln2]$，故体积写成
  $\pi\int_0^{\ln2}(4-e^{2y})^2\,dy=\pi\bigl(16\ln2-\frac{33}4\bigr)$。
-/

/-- 区域 $D$ 的几何刻画：交点 $x=2$、纵向切片与横向反解切片。 -/
abbrev p3_region_stmt : Prop :=
  (∀ x : ℝ, 1 < x → (curve3 x = 0 ↔ x = 2)) ∧
  (∀ x y : ℝ, (x, y) ∈ regionD ↔ 2 ≤ x ∧ x ≤ 5 ∧ 0 ≤ y ∧ y ≤ curve3 x) ∧
  (∀ x y : ℝ, (x, y) ∈ regionD ↔
    0 ≤ y ∧ y ≤ Real.log 2 ∧ 1 + Real.exp (2 * y) ≤ x ∧ x ≤ 5)

/-- 第 3-1 题：区域 $D$ 的面积为 $4\ln2-\frac32$。 -/
abbrev p3_1_stmt : Prop :=
  (∫ x in (2 : ℝ)..5, curve3 x) = 4 * Real.log 2 - 3 / 2

/-- 第 3-2 题：$D$ 绕 $x=5$ 旋转所得旋转体体积为
$\pi\bigl(16\ln2-\frac{33}4\bigr)$。 -/
abbrev p3_2_stmt : Prop :=
  Real.pi * (∫ y in (0 : ℝ)..Real.log 2, (4 - Real.exp (2 * y)) ^ 2) =
    Real.pi * (16 * Real.log 2 - 33 / 4)

/-- 第 3 题总命题：区域刻画、3-1 与 3-2 的合取。 -/
abbrev p3_stmt : Prop :=
  p3_region_stmt ∧ p3_1_stmt ∧ p3_2_stmt

end

end awesome_exams.ma117.final.y2020_fall.p3
