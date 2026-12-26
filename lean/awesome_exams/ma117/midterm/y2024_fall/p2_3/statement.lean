module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_3

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 2-3 题

题面：设 `f(x) = x^3 + 3 x + 1`，用 Newton 法求 `f(x) = 0` 的根，
从 `x_0 = 1` 出发，求 `x_2 =` ____。

答案：`x_2 = -107/333`。

建模要点：Newton 迭代公式 `x_{k+1} = x_k - f(x_k) / f'(x_k)`，
其中 `f'(x) = 3 x^2 + 3`。计算得 `x_1 = 1 - 5/6 = 1/6`，
`f(1/6) = 325/216`，`f'(1/6) = 37/12`，
`x_2 = 1/6 - (325/216)/(37/12) = 1/6 - 325/666 = -107/333`。
命题用 `let` 展开两步迭代并断言最终有理数值，可直接用 `norm_num` 验证。
-/

/-- 第 2-3 题：从 `x_0 = 1` 出发两步 Newton 迭代得 `x_2 = -107/333`。 -/
abbrev p2_3_stmt : Prop :=
  let f : ℝ → ℝ := fun x => x ^ 3 + 3 * x + 1
  let df : ℝ → ℝ := fun x => 3 * x ^ 2 + 3
  let x0 : ℝ := 1
  let x1 : ℝ := x0 - f x0 / df x0
  let x2 : ℝ := x1 - f x1 / df x1
  x2 = -107 / 333

end

end awesome_exams.ma117.midterm.y2024_fall.p2_3
