module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p5

@[expose] public section

open MeasureTheory

/-!
# 2019 秋 MA117 期中 第五大题

题面：计算定积分
`∫_{-1}^{1} |a - t| t² dt`（其中 `a ∈ (-1, 1)`）
与
`∫_{0}^{π} sin(2x) / √(1 - cos x) dx`。

结果分别为 `(a⁴ + 3) / 6` 与 `4√2 / 3`。
-/

/-- 第 5-1 题：含参数 `a ∈ (-1, 1)` 的绝对值定积分。 -/
abbrev p5_1_stmt : Prop :=
  ∀ a : ℝ, a ∈ Set.Ioo (-1 : ℝ) 1 →
    (∫ t in (-1 : ℝ)..1, |a - t| * t ^ 2) = (a ^ 4 + 3) / 6

/-- 第 5-2 题：`sin(2x) / √(1 - cos x)` 在 `[0, π]` 上的定积分。 -/
abbrev p5_2_stmt : Prop :=
  (∫ x in (0 : ℝ)..Real.pi, Real.sin (2 * x) / Real.sqrt (1 - Real.cos x)) =
    4 * Real.sqrt 2 / 3

end

end awesome_exams.ma117.midterm.y2019_fall.p5
