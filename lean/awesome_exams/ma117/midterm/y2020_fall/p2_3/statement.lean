module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2020_fall.p2_3

@[expose] public section

/-!
# 2020 秋 MA117 期中 第 2-3 题

题面：若 `f'(x) = (x + 1/x)²` 且 `f(1) = 1`，求 `f(x)`。

官方答案常数有笔误（写成 `-4/3`，会使 `f(1) = 0`）。正确原函数为：
`f(x) = x³/3 + 2*x - 1/x - 1/3`（验证 `f(1) = 1/3 + 2 - 1 - 1/3 = 1`）。
另外原题未限定 `x > 0`，`x < 0` 分支的不定常数不受 `f(1) = 1` 约束，故此处限定 `x ∈ Set.Ioi 0`。
-/

/-- 第 2-3 题：在 `x > 0` 上由导数与 `f(1) = 1` 确定原函数表达式。 -/
abbrev p2_3_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f ((x + 1 / x) ^ 2) x) →
      f 1 = 1 →
      ∀ x ∈ Set.Ioi (0 : ℝ), f x = x ^ 3 / 3 + 2 * x - 1 / x - 1 / 3

end

end awesome_exams.ma117.midterm.y2020_fall.p2_3
