module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p6

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第六大题

题面：求常数 `a, b` 使得函数
`f(x) = (2x² - x + b)/(x - 1)`（`x > 1`），`f(x) = a`（`x ≤ 1`）
在 `x = 1` 处连续。

答案：`a = 3`，`b = -1`。
建模要点：对 `x > 1` 作多项式除法
`(2x² - x + b)/(x - 1) = 2(x - 1) + 3 + (b + 1)/(x - 1)`，
右极限存在当且仅当 `b + 1 = 0`，此时右极限为 `3`；
连续性要求 `a` 等于该右极限 `3`，且左侧为常数 `a`。
-/

/-- 第 6 题中的分段函数 `f6 a b`。 -/
noncomputable def f6 (a b : ℝ) (x : ℝ) : ℝ :=
  if 1 < x then (2 * x ^ 2 - x + b) / (x - 1) else a

/-- 第六大题：`f6 a b` 在 `x = 1` 连续当且仅当 `a = 3` 且 `b = -1`。 -/
abbrev p6_stmt : Prop :=
  ∀ a b : ℝ, ContinuousAt (f6 a b) 1 ↔ (a = 3 ∧ b = -1)

end

end awesome_exams.ma117.midterm.y2022_fall.p6
