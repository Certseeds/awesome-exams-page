module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p1_5

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 1-5 题

题面：求 `f(x) = (1 - sin x)/(1 + sin x)` 在 `x = π/6` 处的导数。

答案：C（`-4/(3 * √3)`，即 `-4*√3/9`）。
-/

/-- 第 1-5 题：`deriv f (π/6) = -4 / (3 * √3)`。 -/
abbrev p1_5_stmt : Prop :=
  deriv (fun x : ℝ => (1 - Real.sin x) / (1 + Real.sin x)) (Real.pi / 6) =
    -(4 : ℝ) / (3 * Real.sqrt 3)

end

end awesome_exams.ma117.midterm.y2020_fall.p1_5
