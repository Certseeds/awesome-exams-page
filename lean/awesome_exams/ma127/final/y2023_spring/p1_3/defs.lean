module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p1_3

@[expose] public section

/-!
# MA127 2023 春 期末 选择题 1-3 的给定对象

题面考察级数
$$\sum_{n=1}^{\infty}\left(1-\frac{a}{n}\right)^{n^{2}}.$$
这里用 `SummationFilter.conditional ℕ` 表示按自然顺序部分和收敛
（实数列的无条件 `Summable` 等价于绝对收敛，不适用于含负项或端点条件收敛的情形）。
-/

/-- 级数第 $n+1$ 项（对应原级数下标 $n=1,2,\dots$）：
$\left(1-\frac{a}{n+1}\right)^{(n+1)^2}$。 -/
noncomputable def term13 (a : ℝ) (n : ℕ) : ℝ :=
  (1 - a / ((n : ℝ) + 1)) ^ ((n + 1) ^ 2)

/-- 级数在参数 $a$ 处按通常部分和意义收敛。 -/
noncomputable def convergesAt13 (a : ℝ) : Prop :=
  Summable (fun n : ℕ => term13 a n) (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.final.y2023_spring.p1_3
