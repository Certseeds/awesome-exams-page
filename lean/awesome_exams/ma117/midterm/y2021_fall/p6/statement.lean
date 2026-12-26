module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p6

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第六大题

计算下列定积分：
- 6-1：`∫_{-π/2}^{π/2} √(cos x - cos³ x) dx`。
  答案 `4 / 3`。提示：`cos x - cos³ x = cos x * sin² x`，在 `[-π/2, π/2]` 上
  `cos x ≥ 0`，故被积函数等于 `cos x * |sin x|`，对称区间分段积分。
- 6-2：`∫_{3/2}^{4} (x + 1) / √(2x + 1) dx`。
  答案 `11 / 3`。提示：区间 `[3/2, 4]` 上 `2x + 1 ≥ 4 > 0`，换元 `u = 2x + 1` 即得。
-/

/-- 第 6-1 题：`∫_{-π/2}^{π/2} √(cos x - cos³ x) dx = 4/3`。 -/
abbrev p6_1_stmt : Prop :=
  ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (Real.cos x - Real.cos x ^ 3) = 4 / 3

/-- 第 6-2 题：`∫_{3/2}^{4} (x + 1) / √(2x + 1) dx = 11/3`。 -/
abbrev p6_2_stmt : Prop :=
  ∫ x in (3 / 2 : ℝ)..(4 : ℝ), (x + 1) / Real.sqrt (2 * x + 1) = 11 / 3

end

end awesome_exams.ma117.midterm.y2021_fall.p6
