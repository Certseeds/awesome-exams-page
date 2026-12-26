module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p1_3

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 1-3 题

题面：函数 `g(x) = x² + 6` 在 `0 ≤ x ≤ 6` 上的平均值。

答案：B（`18`）。平均值为 `(1/6) * ∫₀⁶ (x² + 6) dx = (72 + 36)/6 = 18`。
-/

/-- 第 1-3 题：`g(x) = x² + 6` 在 `[0, 6]` 上的平均值为 `18`。 -/
abbrev p1_3_stmt : Prop :=
  (1 / (6 - 0)) * (∫ x in (0 : ℝ)..6, (x ^ 2 + 6)) = 18

end

end awesome_exams.ma117.midterm.y2020_fall.p1_3
