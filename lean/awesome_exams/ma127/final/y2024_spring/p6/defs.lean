module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p6

open Filter
open scoped Topology BigOperators

@[expose] public section

/-!
# MA127 2024 春 期末 第六题的给定对象

题面：数列 $a_n$ 单调递减且 $\lim_{n\to\infty}a_n=0$；
若部分和 $S_n=\sum_{k=1}^n a_k$ 无界，求幂级数
$\sum_{n=1}^{\infty}a_n(x-1)^n$ 的收敛区间。

这里把题面数列 $a_1,a_2,\dots$ 记为 `a : ℕ → ℝ` 的
`a 0, a 1, ...`，即 `a n` 表示 $a_{n+1}$。幂级数在 $x$ 处按
自然顺序部分和收敛，使用 `SummationFilter.conditional ℕ`
以正确区分端点处的条件收敛与发散。
-/

/-- 幂级数 $\sum_{n=1}^{\infty}a_n(x-1)^n$ 在 $x$ 处按自然顺序
部分和收敛（`a n` 代表 $a_{n+1}$）。 -/
noncomputable def convergesAt6 (a : ℕ → ℝ) (x : ℝ) : Prop :=
  Summable (fun n : ℕ => a n * (x - 1) ^ (n + 1))
    (SummationFilter.conditional ℕ)

/-- 数列单调不增（`a n` 代表 $a_{n+1}$）。 -/
def IsDecreasing6 (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a (n + 1) ≤ a n

/-- 数列趋于 $0$（`a n` 代表 $a_{n+1}$）。 -/
def HasLimitZero6 (a : ℕ → ℝ) : Prop :=
  Tendsto a atTop (𝓝 (0 : ℝ))

/-- 部分和 $S_N=\sum_{k=1}^{N}a_k$ 无上界。 -/
def PartialSumsUnbounded6 (a : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, B < ∑ k ∈ Finset.range N, a k

end

end awesome_exams.ma127.final.y2024_spring.p6
