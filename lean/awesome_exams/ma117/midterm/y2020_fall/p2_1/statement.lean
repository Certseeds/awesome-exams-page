module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

open MeasureTheory

namespace awesome_exams.ma117.midterm.y2020_fall.p2_1

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 2-1 题

题面：计算 `∫_{-π/2}^{π/2} (sin x)^5 * (cos x)^3 dx`。

答案：`0`。被积函数为奇函数，积分区间关于原点对称。
-/

/-- 第 2-1 题：奇函数在对称区间上的积分为 `0`。 -/
abbrev p2_1_stmt : Prop :=
  ∫ x in (-Real.pi / 2)..(Real.pi / 2), (Real.sin x) ^ 5 * (Real.cos x) ^ 3 = 0

end

end awesome_exams.ma117.midterm.y2020_fall.p2_1
