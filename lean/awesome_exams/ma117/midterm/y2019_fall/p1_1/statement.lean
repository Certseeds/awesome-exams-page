module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2019_fall.p1_1

@[expose] public section

/-!
# 2019 秋 MA117 期中 第 1-1 题

题面：`f'` 在 `(0, 1)` 上有界，则 `f` 在 `(0, 1)` 上有界。

判断：真（官方答案 TRUE）。由 Lagrange 中值定理，固定 `x₀ = 1/2`，
对任意 `x ∈ (0, 1)` 有 `|f x - f (1/2)| ≤ |M| * |x - 1/2| ≤ |M|`。
-/

/-- 第 1-1 题：`f'` 在 `(0, 1)` 上有界蕴含 `f` 在 `(0, 1)` 上有界。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (f : ℝ → ℝ),
    DifferentiableOn ℝ f (Set.Ioo 0 1) →
      (∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv f x| ≤ M) →
      ∃ B : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, |f x| ≤ B

end

end awesome_exams.ma117.midterm.y2019_fall.p1_1
