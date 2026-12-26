module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_4

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 2-4 题

题面：若 `f(x) + x sin(f(x)) = x^2 + 1`，则 `f'(0) =` ____。

答案：`-sin 1`。

建模要点：在 `x = 0` 处代入恒等式得 `f(0) = 1`；
对恒等式在 `0` 处求导得 `f'(0) + sin(f(0)) + 0 * (cos(f(0)) f'(0)) = 0`，
即 `f'(0) + sin 1 = 0`，故 `f'(0) = -sin 1`。
命题对满足局部恒等式且 `f` 在 `0` 可导的函数全称量化，
局部性通过 `x ∈ (-1, 1)` 保证；记 `fp = f'(0)`。
-/

/-- 第 2-4 题：由隐式方程推出 `f'(0) = -sin 1`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (fp : ℝ),
    HasDerivAt f fp 0 →
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, f x + x * Real.sin (f x) = x ^ 2 + 1) →
    fp = -Real.sin 1

end

end awesome_exams.ma117.midterm.y2024_fall.p2_4
