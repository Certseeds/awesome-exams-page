module

public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p3

@[expose] public section

/-!
# 2024 秋 MA117 期中 第三大题

题面：在椭圆 `x^2/4 + y^2 = 1` 内接矩形，问矩形尺寸取何值时面积最大？
最大面积是多少？

答案：边长 `2√2` 与 `√2`，最大面积 `4`。

建模要点：设矩形与坐标轴平行，第一象限顶点为 `(X, Y)`，
`X, Y ≥ 0`，约束为 `X^2/4 + Y^2 = 1`，面积为 `4 X Y`。
- 上界：由 `0 ≤ (X/2 - Y)^2` 展开及约束得 `X Y ≤ 1`，故 `4 X Y ≤ 4`；
- 取等：`X = √2, Y = √2/2` 满足约束，边长 `2√2`、`√2`，面积 `4`。
命题为“所有内接矩形面积 ≤ 4”与“存在尺寸为 `2√2 × √2`（即 `X = √2, Y = √2/2`）
的内接矩形且面积达到 4”的合取。
-/

/-- 第三大题：椭圆内接矩形最大面积为 `4`，尺寸为 `2√2 × √2`。 -/
abbrev p3_stmt : Prop :=
  (∀ X Y : ℝ,
    0 ≤ X → 0 ≤ Y → X ^ 2 / 4 + Y ^ 2 = 1 → 4 * X * Y ≤ 4) ∧
  ∃ X Y : ℝ,
    0 ≤ X ∧ 0 ≤ Y ∧ X ^ 2 / 4 + Y ^ 2 = 1 ∧
    2 * X = 2 * Real.sqrt 2 ∧ 2 * Y = Real.sqrt 2 ∧ 4 * X * Y = 4

end

end awesome_exams.ma117.midterm.y2024_fall.p3
