module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p1_3

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 1-3 题

题面：设 `f(x)` 在 `[0, 1]` 上二阶可导且 `f''(x) > 0`，则下列哪项正确？
(A) `f'(1) > f'(0) > f(1) - f(0)`；
(B) `f'(1) > f(1) - f(0) > f'(0)`；
(C) `f(1) - f(0) > f'(1) > f'(0)`；
(D) `f'(0) > f(1) - f(0) > f'(1)`。

答案：(B)。

建模要点：“在 `[0, 1]` 上二阶可导且 `f'' > 0`” 按标准分析写法拆为：
`f` 在 `[0, 1]` 连续、`f` 在 `(0, 1)` 可微、`deriv f` 在 `[0, 1]` 连续、
且 `deriv (deriv f) > 0` 于 `(0, 1)`。
证明时由 MVT 存在 `c ∈ (0, 1)` 使 `f'(c) = f(1) - f(0)`；
又 `deriv f` 在 `[0, 1]` 上严格递增（`strictMonoOn_of_deriv_pos`），
故 `f'(0) < f'(c) < f'(1)`，即选项 (B)。
-/

/-- 第 1-3 题：当 `f'' > 0` 于 `(0, 1)` 时 `f'(1) > f(1) - f(0) > f'(0)`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    ContinuousOn f (Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x) →
    ContinuousOn (deriv f) (Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv f) x) →
    deriv f 1 > f 1 - f 0 ∧ f 1 - f 0 > deriv f 0

end

end awesome_exams.ma117.midterm.y2024_fall.p1_3
