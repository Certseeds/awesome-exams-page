module

public import awesome_exams.ma101a.midterm.y2020_fall.p5.statement

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

set_option linter.style.header false
set_option linter.dupNamespace false

namespace awesome_exams.ma101a.midterm.y2020_fall.p5

public section

/-! ### 证明

按题面约定，记 `f : ℝ → ℝ` 连续且 `Tendsto f (Filter.cocompact ℝ) atTop`
（即 $|x| \to \infty$ 时 $f(x) \to +\infty$）。Mathlib 的
`Continuous.exists_forall_le` 正是这一结论：连续函数若沿余紧滤子趋于 `atTop`，
则存在全局最小点。直接应用即可得到 `∃ x0, ∀ x, f x0 ≤ f x`。

等价地，可展开为经典论证：取 $M = f(0)$，由余紧收敛存在紧集 $K$ 使 $K$ 外
$f > M$；在非空紧集 $K$ 上连续函数取到最小值 $f(x_0)$，且 $x_0 \in K$ 给出
$f(x_0) \le M$，于是 $K$ 外 $f(x) > M \ge f(x_0)$，合并得 $x_0$ 为全局最小点。
-/

/-- 第 5 题：若 `f : ℝ → ℝ` 在 $\mathbb{R}$ 上连续，且
$\lim_{x \to \infty} f(x) = +\infty$（即 `Tendsto f (Filter.cocompact ℝ) atTop`），
则 `f` 在 $\mathbb{R}$ 上有最小值：存在 `x0 : ℝ`，使 `∀ x : ℝ, f x0 ≤ f x`。 -/
theorem p5 : p5_stmt := by
  intro f hf h
  exact hf.exists_forall_le h

end

end awesome_exams.ma101a.midterm.y2020_fall.p5
