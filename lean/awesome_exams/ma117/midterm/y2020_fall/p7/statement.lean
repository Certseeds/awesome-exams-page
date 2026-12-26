module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p7

@[expose] public section

/-!
# 2020 秋 MA117 期中 第七大题

题面：求曲线 `y = x²` 与 `y = 2x - x²` 所围区域的面积。

两曲线交于 `x = 0` 与 `x = 1`，在 `[0, 1]` 上 `x² ≤ 2x - x²`，面积 `∫₀¹ (2x - 2x²) dx = 1/3`。
-/

/-- 两曲线围成的平面区域（用平面上 Lebesgue 测度 `volume` 度量面积）。 -/
def region7 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 2 * p.1 - p.1 ^ 2}

/-- 第 7 题：区域面积为 `1/3`。 -/
abbrev p7_stmt : Prop :=
  MeasureTheory.volume region7 = ENNReal.ofReal (1 / 3)

end

end awesome_exams.ma117.midterm.y2020_fall.p7
