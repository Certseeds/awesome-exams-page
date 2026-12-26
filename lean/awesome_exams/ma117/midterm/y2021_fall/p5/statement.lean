module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p5

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第五大题

题面：区域 `R` 由 `x` 轴、直线 `x = π/4` 和曲线
`f(x) = tan²x / x`（`0 < x ≤ π/4`），`f(0) = 0` 所围成，绕 `y` 轴旋转，求体积。

答案：体积为 `2π - π²/2`。
建模要点：在 Lean 中全函数除法使 `x = 0` 时 `Real.tan 0 ^ 2 / 0 = 0`，与分段定义
`f(0) = 0` 自动一致，故无需 `if` 分段。区域写作右半平面内
`0 ≤ x ≤ π/4 ∧ 0 ≤ y ≤ tan²x / x`。
绕 `y` 轴旋转体用柱坐标半径表示：三维点 `(u, y, w)` 属于旋转体当且仅当
`(√(u² + w²), y)` 属于原区域 `R`（原区域 `x ≥ 0`，单支精确刻画）。
-/

/-- 区域 `R`：由 x 轴、`x = π/4` 与 `y = tan²x / x`（`x = 0` 处自然为 0）围成。 -/
abbrev regionR : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ Real.pi / 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.tan p.1 ^ 2 / p.1}

/-- 平面区域 `D` 绕 `y` 轴（直线 `x = 0`）旋转所得的三维点集。 -/
abbrev revolveY (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {q : ℝ × ℝ × ℝ | (Real.sqrt (q.1 ^ 2 + q.2.2 ^ 2), q.2.1) ∈ D}

/-- 第五大题：区域 `R` 绕 `y` 轴旋转所得旋转体的体积为 `2π - π²/2`。 -/
abbrev p5_stmt : Prop :=
  MeasureTheory.volume (revolveY regionR) = ENNReal.ofReal (2 * Real.pi - Real.pi ^ 2 / 2)

end

end awesome_exams.ma117.midterm.y2021_fall.p5
