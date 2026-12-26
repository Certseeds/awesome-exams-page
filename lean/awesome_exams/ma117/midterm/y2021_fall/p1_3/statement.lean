module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_3

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 1-3 题

题面：函数 `f(x)` 在 `x = 0` 处连续，且满足 `lim_{x → 0} f(x)/x = 2`。则必有：
(A) `f(0) = 1, f'(0) = 2`；(B) `f(0) = 0, f'(0) = 0`；(C) `f(0) = 0, f'(0) = 2`；
(D) 前面 3 个选项都不对。

正确选项为 (C)。
建模要点：极限必须使用去心邻域滤子 `𝓝[≠] (0 : ℝ)`（因为 Lean 中 `f 0 / 0 = 0`），
结论写为 `f 0 = 0 ∧ deriv f 0 = 2`。
-/

/-- 第 1-3 题：连续且去心极限 `f x / x → 2` 蕴含 `f 0 = 0` 且 `deriv f 0 = 2`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ f : ℝ → ℝ, ContinuousAt f 0 →
    Filter.Tendsto (fun x => f x / x) (𝓝[≠] (0 : ℝ)) (𝓝 2) →
    f 0 = 0 ∧ deriv f 0 = 2

end

end awesome_exams.ma117.midterm.y2021_fall.p1_3
