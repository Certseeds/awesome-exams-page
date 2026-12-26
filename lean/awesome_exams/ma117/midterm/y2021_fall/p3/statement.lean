module

public import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep (for `open Filter Topology MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第三大题

题面：两个点 `P(a, 0)` 和 `Q(0, b)` 与原点 `O(0, 0)` 组成三角形，若线段 `PQ` 长度为 20，
则 `△OPQ` 的最大面积为多少？此时 `a` 和 `b` 的值分别是多少？

答案：最大面积为 `100`，此时 `|a| = |b| = 10√2`（正半轴情形即 `a = b = 10√2`）。
建模要点：`|OP| = |a|`、`|OQ| = |b|` 且 `PQ ⊥` 两坐标轴方向，直角三角形面积
为 `(1/2) * |a * b|`。命题给出上界 `≤ 100` 对一切满足 `a^2 + b^2 = 20^2` 的实数 `a, b`
成立，且存在取等点（可取 `a = b = 10 * Real.sqrt 2`）。
-/

/-- 第三大题：斜边长为 20 的直角三角形面积上界为 100 且可达；取等时 `a² = b² = 200`。 -/
abbrev p3_stmt : Prop :=
  (∀ a b : ℝ, a ^ 2 + b ^ 2 = 20 ^ 2 → (1 / 2) * |a * b| ≤ 100) ∧
  (∃ a b : ℝ, a ^ 2 + b ^ 2 = 20 ^ 2 ∧ (1 / 2) * |a * b| = 100 ∧
    a ^ 2 = 200 ∧ b ^ 2 = 200)

end

end awesome_exams.ma117.midterm.y2021_fall.p3
