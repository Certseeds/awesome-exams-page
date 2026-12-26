module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs -- shake: keep (for `open MeasureTheory`)

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2021_fall.p1_2

open Filter Topology MeasureTheory

@[expose] public section

/-!
# 2021 秋 MA117 期中 第 1-2 题

题面：函数 `f(x), g(x)` 为恒正可微函数，且满足
`f'(x) g(x) - f(x) g'(x) < 0`（题面写 `∀ x ∈ [a, b]`，建模取开区间可导加闭区间连续）。
则当 `a < x < b` 时必有哪个不等式成立？

正确选项为 (A)：`f(x) * g(b) > f(b) * g(x)`。
建模要点：补充 `a < b`、`ContinuousOn`（保证 Lagrange/Cauchy 型单调性可用），
对商 `f / g` 在 `[a, b]` 上严格递减，结合 `g > 0` 交叉相乘即得。
-/

/-- 第 1-2 题：由 `f'g - fg' < 0` 与恒正性推出 `f x * g b > f b * g x`。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (f g : ℝ → ℝ) (a b : ℝ), a < b →
    ContinuousOn f (Set.Icc a b) →
    ContinuousOn g (Set.Icc a b) →
    (∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x) →
    (∀ x ∈ Set.Icc a b, 0 < g x) →
    (∀ x ∈ Set.Icc a b, 0 < f x) →
    (∀ x ∈ Set.Ioo a b, deriv f x * g x - f x * deriv g x < 0) →
    ∀ x ∈ Set.Ioo a b, f x * g b > f b * g x

end

end awesome_exams.ma117.midterm.y2021_fall.p1_2
