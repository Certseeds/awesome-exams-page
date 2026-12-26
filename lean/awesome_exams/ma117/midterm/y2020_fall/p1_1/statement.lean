module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_1

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 1-1 题

题面：`f(x) = |x| * sin x`，求使 `f^(n)(0)` 存在的最大 `n`（选项 0, 1, 2, 3）。

答案：B（`n = 1`）。
`f` 在 `0` 处一阶可导且 `f'(0) = 0`；`deriv f` 在 `0` 处不可导（左差商趋于 `-2`，右差商趋于 `2`）。
-/

/-- 第 1-1 题：`f` 在 `0` 可导，但 `deriv f` 在 `0` 不可导。 -/
abbrev p1_1_stmt : Prop :=
  let f : ℝ → ℝ := fun x => |x| * Real.sin x
  DifferentiableAt ℝ f 0 ∧ ¬ DifferentiableAt ℝ (deriv f) 0

end

end awesome_exams.ma117.midterm.y2020_fall.p1_1
