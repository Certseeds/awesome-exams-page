module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 2-1 题

题面：设
`f(x) = √(1 - (x - 1)^2)`（`0 ≤ x ≤ 2`），
`f(x) = -√(4 - (x - 4)^2)`（`2 ≤ x ≤ 6`），
根据定积分与面积的关系，求 `∫_0^6 f(x) dx =` ____。

答案：`-3π/2`。

建模要点：定义分段函数 `f21`：在 `[0, 2]` 为上半单位圆（圆心 `(1, 0)`，半径 `1`），
在 `[2, 6]` 为半径 `2` 的下半圆（圆心 `(4, 0)`）。
`[0, 2]` 上积分（面积）为 `π/2`，`[2, 6]` 上积分为 `-2π`，合计 `-3π/2`。
在 Lean 中 `Real.sqrt` 对负数取 `0`，定义域外不影响 `[0, 6]` 上的积分值。
-/

/-- 第 2-1 题中的分段函数 `f21`。 -/
noncomputable def f21 (x : ℝ) : ℝ :=
  if x ≤ 2 then Real.sqrt (1 - (x - 1) ^ 2) else -Real.sqrt (4 - (x - 4) ^ 2)

/-- 第 2-1 题：`∫_0^6 f21 = -3π/2`。 -/
abbrev p2_1_stmt : Prop :=
  (∫ x in (0 : ℝ)..6, f21 x) = -((3 : ℝ) / 2) * Real.pi

end

end awesome_exams.ma117.midterm.y2024_fall.p2_1
