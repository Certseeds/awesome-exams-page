module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# 2025 秋 MA117 期中 第 2-1 题（填空）

题面：$f(x) = \int_1^x (2 - t^{-1/2})\,dt$（$x > 0$）的单调递减开区间为 ______。

答案：$(0, 1/4)$。

建模与核验：
- 由微积分基本定理（被积函数在 $t > 0$ 上连续），对 $x > 0$ 有
  $f'(x) = 2 - 1/\sqrt{x}$。
- $f'(x) < 0 \iff 0 < x < 1/4$；$f'(x) > 0 \iff x > 1/4$。
- 故 `f21` 在 `(0, 1/4)` 上严格递减（`StrictAntiOn`）。
-/

/-- 第 2-1 题给定的变上限积分函数 `f(x) = ∫_1^x (2 - 1/√t) dt`（`x > 0`）。 -/
noncomputable def f21 (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, (2 - 1 / Real.sqrt t)

/-- 第 2-1 题：`f21` 在区间 `(0, 1/4)` 上严格递减。 -/
abbrev p2_1_stmt : Prop :=
  StrictAntiOn f21 (Set.Ioo (0 : ℝ) (1 / 4))

end

end awesome_exams.ma117.midterm.y2025_fall.p2_1
