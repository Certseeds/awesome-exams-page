module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p1_1

@[expose] public section

/-!
# MA127 2022 春 期末 选择题 1-1 的给定对象

题面考察幂级数
$$\sum_{n=1}^{\infty}\frac{x^n}{n\,3^n}$$
的收敛区间。这里把级数改写为从 `n = 0` 开始的序列
`term x n` $= \frac{x^{n+1}}{(n+1)3^{n+1}}$，
并按通常的级数收敛（部分和极限）口径使用
`SummationFilter.conditional ℕ`。
-/

/-- 幂级数 $\sum_{n=1}^{\infty} x^n/(n\,3^n)$ 的第 `n + 1` 项。 -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  x ^ (n + 1) / ((n + 1 : ℝ) * (3 : ℝ) ^ (n + 1))

/-- 该幂级数在 `x` 处按部分和收敛。 -/
noncomputable def convergesAt (x : ℝ) : Prop :=
  Summable (fun n : ℕ => term x n) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2022_spring.p1_1
