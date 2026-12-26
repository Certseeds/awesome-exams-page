module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.midterm.y2024_fall.p2_5

open Filter Topology

@[expose] public section

/-!
# 2024 秋 MA117 期中 第 2-5 题

题面：若 `lim_{x → ∞} f'(x) = 10`，则
`lim_{x → ∞} (f(x + 10) - f(x)) =` ____。

答案：`100`。

建模要点：对 `x > 0` 在 `[x, x + 10]` 上用 Lagrange 中值定理，
存在 `c ∈ (x, x + 10)` 使 `f(x + 10) - f(x) = 10 * f'(c)`；
当 `x → ∞` 时 `c → ∞`，由 `f'(c) → 10` 得极限 `10 * 10 = 100`。
仅需 `f` 在 `(0, ∞)` 上可导（`x > 0` 足够）。
-/

/-- 第 2-5 题：`f'(x) → 10` 推出 `f(x + 10) - f(x) → 100`。 -/
abbrev p2_5_stmt : Prop :=
  ∀ f : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x) →
    Filter.Tendsto (deriv f) Filter.atTop (𝓝 (10 : ℝ)) →
    Filter.Tendsto (fun x : ℝ => f (x + 10) - f x) Filter.atTop (𝓝 (100 : ℝ))

end

end awesome_exams.ma117.midterm.y2024_fall.p2_5
