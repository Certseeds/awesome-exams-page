module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2022_fall.p1_3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2022 秋 MA117 期中 第 1-3 题

题面：计算定积分
`∫_{π/6}^{π/2} (cos x / sin² x + cos x) dx`，
选项：(A) `3/2`，(B) `2/3`，(C) `-3/2`，(D) `-2/3`。

正确选项为 (A) `3/2`。
建模要点：原函数为 `-1/sin x + sin x`；在 `[π/6, π/2]` 上 `sin x > 0`，
可用 `intervalIntegral.integral_eq_sub_of_hasDerivAt` 验证：
在 `π/2` 处取值 `0`，在 `π/6` 处取值 `-2 + 1/2 = -3/2`，差为 `3/2`。
-/

/-- 第 1-3 题：定积分值为 `3/2`。 -/
abbrev p1_3_stmt : Prop :=
  ∫ x in (Real.pi / 6)..(Real.pi / 2),
    (Real.cos x / Real.sin x ^ 2 + Real.cos x) = 3 / 2

end

end awesome_exams.ma117.midterm.y2022_fall.p1_3
