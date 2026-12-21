module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p1_1

open Filter
open scoped Topology

@[expose] public section

/-!
# MA127 2019 春 期末 判断题 1-1

原题面：若 $a_n>0\ (\forall n)$ 且 $\lim_{n\to\infty} n a_n=0$，则
$\sum_{n=1}^{\infty}a_n$ 收敛。

答案：**错**。取 $a_n=\dfrac{1}{n\ln(n+1)}$（$n\ge1$，另取 $a_0=1$ 无影响），
则 $a_n>0$，且
$$n a_n=\frac{n}{n\ln(n+1)}\to0,$$
但 $\sum_{n\ge1}a_n$ 由积分判别法（或柯西凝聚判别法/二进分块）发散。故原全称断言不成立。

形式化约定：
- 用 `a : ℕ → ℝ` 表示数列，并用 `a (n+1)` 对应题面的 $a_n$（$n\ge1$）；
- $\lim n a_n=0$ 写作 `Tendsto (fun n => (n+1 : ℝ) * a (n+1)) atTop (𝓝 0)`；
- 级数收敛用 `Summable (fun n : ℕ => a (n+1))`；
- 命题取原全称陈述的否定。
-/

/-- 第 1-1 题（判断为假）：断言“$a_n>0$ 且 $\lim n a_n=0$ 则
$\sum a_n$ 收敛”的否定。 -/
abbrev p1_1_stmt : Prop :=
  ¬ (∀ a : ℕ → ℝ,
      (∀ n : ℕ, 0 < a (n + 1)) →
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a (n + 1)) atTop (𝓝 0) →
      Summable (fun n : ℕ => a (n + 1)))

end

end awesome_exams.ma127.final.y2019_spring.p1_1
