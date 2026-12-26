module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p8

@[expose] public section

/-!
# 2020 秋 MA117 期中 第八大题

题面：求由 `y = 2x - 1`、`y = √x` 与 `y` 轴（`x = 0`）围成的区域绕直线 `x = -1` 旋转所得立体的体积。

区域在 `0 ≤ x ≤ 1` 上满足 `2x - 1 ≤ y ≤ √x`（两曲线在 `x = 1` 相交）。绕 `x = -1` 旋转后，
到旋转轴距离 `r = x - (-1) = x + 1 ∈ [1, 2]`。三维点坐标记为 `(X, Y, Z)`，其中 `Y` 为原平面纵坐标，
旋转轴为直线 `X = -1, Z = 0`，点半径 `r = √((X+1)² + Z²)`；由于 `D` 全在轴右侧，用单支
`(-1 + r, Y) ∈ D` 即可精确刻画旋转体点集（三维 Lebesgue 测度由乘积测度给出）。
-/

/-- 由 `y = 2x - 1`、`y = √x` 与 `y` 轴围成的平面区域。 -/
def region8 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ Real.sqrt p.1}

/-- 平面区域 `D` 绕直线 `x = -1` 旋转所得的三维点集，点类型为 `(X, (Y, Z))`。 -/
def revolveXNeg1 (D : Set (ℝ × ℝ)) : Set (ℝ × (ℝ × ℝ)) :=
  {p : ℝ × (ℝ × ℝ) | (-1 + Real.sqrt ((p.1 + 1) ^ 2 + p.2.2 ^ 2), p.2.1) ∈ D}

/-- 第 8 题：旋转体体积为 `9 * π / 5`（壳法：`2π ∫₀¹ (x+1)(√x - (2x-1)) dx = 9π/5`）。 -/
abbrev p8_stmt : Prop :=
  MeasureTheory.volume (revolveXNeg1 region8) = ENNReal.ofReal (9 * Real.pi / 5)

end

end awesome_exams.ma117.midterm.y2020_fall.p8
