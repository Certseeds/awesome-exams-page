module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 1-1 题

题面：已知
`∫_1^5 f(x) dx = 3`，`∫_5^6 f(x) dx = 2`，`∫_1^6 g(x) dx = 2`，
求 `∫_1^6 (f(x) - 2 g(x)) dx`。
选项：(A) `-1`，(B) `1`，(C) `3`，(D) 以上都不对。

答案：(B) `1`。

建模要点：先由相邻区间可加性得 `∫_1^6 f = 3 + 2 = 5`，
再由线性性 `∫_1^6 (f - 2 g) = 5 - 2 * 2 = 1`。
为忠实于定积分定义，命题全称量化所有满足积分条件的函数 `f, g`，
可积性前提写作 `IntervalIntegrable`（`f` 分别在 `[1, 5]`、`[5, 6]` 上可积，
`g` 在 `[1, 6]` 上可积）。
-/

/-- 第 1-1 题：由已知三个定积分值推出 `∫_1^6 (f - 2 g) = 1`。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (f g : ℝ → ℝ),
    IntervalIntegrable f volume (1 : ℝ) 5 →
    IntervalIntegrable f volume (5 : ℝ) 6 →
    IntervalIntegrable g volume (1 : ℝ) 6 →
    (∫ x in (1 : ℝ)..5, f x) = 3 →
    (∫ x in (5 : ℝ)..6, f x) = 2 →
    (∫ x in (1 : ℝ)..6, g x) = 2 →
    (∫ x in (1 : ℝ)..6, (f x - 2 * g x)) = 1

end

end awesome_exams.ma117.midterm.y2024_fall.p1_1
