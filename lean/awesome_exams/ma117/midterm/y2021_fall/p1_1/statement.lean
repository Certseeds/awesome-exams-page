module

public import Mathlib.MeasureTheory.OuterMeasure.Defs -- shake: keep (for `open Filter Topology MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_1

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 1-1 题

题面：方程 `x^3 - 12 x + 19 = 0` 的实根的个数为多少？
选项：(A) 0  (B) 1  (C) 2  (D) 3。

正确选项为 (B)，恰有 1 个实根。
建模为实根集合的基数为 1（等价地存在唯一实根），证明提示：
导数 `3(x^2 - 4)` 在 `(-∞, -2)`、`(-2, 2)`、`(2, ∞)` 上分别增、减、增，
极大值 `f(-2) = 35 > 0`、极小值 `f(2) = 3 > 0`，故仅穿过 x 轴一次。
-/

/-- 第 1-1 题：方程 `x^3 - 12 x + 19 = 0` 恰有 1 个实根。 -/
abbrev p1_1_stmt : Prop :=
  ∃! x : ℝ, x ^ 3 - 12 * x + 19 = 0

end

end awesome_exams.ma117.midterm.y2021_fall.p1_1
