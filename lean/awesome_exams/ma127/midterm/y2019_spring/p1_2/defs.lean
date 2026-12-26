module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_2

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-2 的给定对象

题面幂级数
$$\sum_{n=1}^{\infty}a_n(x-1)^n.$$
将下标平移到 $n+1$（$n\ge0$）并记通项为
$a_{n+1}(x-1)^{n+1}$；级数收敛按通常部分和极限语义用
`SummationFilter.conditional ℕ` 表示（默认 `Summable` 对实数列等价于
绝对可和，不能刻画端点处的条件收敛）。
-/

/-- 幂级数 $\sum_{n=1}^{\infty}a_n(x-1)^n$ 在 $x$ 处按通常部分和语义收敛。 -/
noncomputable def series12 (a : ℕ → ℝ) (x : ℝ) : Prop :=
  Summable (fun n : ℕ => a (n + 1) * (x - 1) ^ (n + 1))
    (SummationFilter.conditional ℕ)

end

end awesome_exams.ma127.midterm.y2019_spring.p1_2
