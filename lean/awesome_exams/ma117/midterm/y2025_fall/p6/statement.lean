module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2025_fall.p6

open Filter Topology

@[expose] public section

/-!
# 2025 秋 MA117 期中 第六大题

题面：设 $f(x) = \dfrac{x}{1 + x^2}$。
(1) 求 $f$ 的局部极值点及局部极值；
(2) 求 $f$ 图形凹向上与凹向下的开区间；
(3) 作图。

答案：
- 6-1：$f$ 在 $x = -1$ 取局部极小值 $f(-1) = -1/2$，在 $x = 1$ 取局部极大值 $f(1) = 1/2$。
- 6-2：$f''(x) = \dfrac{2x(x^2 - 3)}{(1 + x^2)^3}$，故
  凹向上（`ConvexOn`）区间为 $(-\sqrt{3}, 0)$ 与 $(\sqrt{3}, +\infty)$；
  凹向下（`ConcaveOn`）区间为 $(-\infty, -\sqrt{3})$ 与 $(0, \sqrt{3})$。
- 6-3：作图题，不形式化。

建模与核验：
- $f'(x) = \dfrac{1 - x^2}{(1 + x^2)^2}$，$f'(\pm 1) = 0$，$f''(\mp 1)$ 的符号给出
  极小/极大；`IsLocalMin`/`IsLocalMax` 直接记录极值点，并给出极值。
- 凹性用 `ConvexOn ℝ s f` / `ConcaveOn ℝ s f` 直接表述（注意 Mathlib 参数顺序为
  集合在前、函数在后），可由 `convexOn_of_deriv2_nonneg` / `concaveOn_of_deriv2_nonpos`
  （或开区间上的带撇版本）及二阶导符号分区间证明。
-/

/-- 第六大题给定的函数 `f(x) = x / (1 + x^2)`。 -/
noncomputable def f6 (x : ℝ) : ℝ :=
  x / (1 + x ^ 2)

/-- 第 6-1 题：`f6` 在 `-1` 取局部极小值 `-1/2`，在 `1` 取局部极大值 `1/2`。 -/
abbrev p6_1_stmt : Prop :=
  IsLocalMin f6 (-1) ∧ f6 (-1) = -1 / 2 ∧ IsLocalMax f6 1 ∧ f6 1 = 1 / 2

/-- 第 6-2 题：`f6` 在 `(-√3, 0)`、`(√3, ∞)` 凹向上，在 `(-∞, -√3)`、`(0, √3)` 凹向下。 -/
abbrev p6_2_stmt : Prop :=
  ConvexOn ℝ (Set.Ioo (-Real.sqrt 3) 0) f6 ∧
    ConvexOn ℝ (Set.Ioi (Real.sqrt 3)) f6 ∧
    ConcaveOn ℝ (Set.Iio (-Real.sqrt 3)) f6 ∧
    ConcaveOn ℝ (Set.Ioo 0 (Real.sqrt 3)) f6

end

end awesome_exams.ma117.midterm.y2025_fall.p6
