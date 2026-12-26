module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_1

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-1

原题面：若 $a_n<0$（$n>1000$）且 $\sum_{n=1}^{\infty}a_n$ 收敛，
则 $\sum_{n=1}^{\infty}a_n^2$ 可能发散。

答案：**错**。由 $a_n<0$（$n>1000$）及 $\sum a_n$ 收敛可得
$\sum|a_n|=\sum_{n=1}^{1000}|a_n|-\sum_{n=1001}^{\infty}a_n$ 收敛，
从而 $a_n\to0$；去掉有限多项后 $a_n^2\le |a_n|$，
故 $\sum a_n^2$ 收敛，不可能发散。

形式化约定：
- 原断言为“前提成立而结论可能失败”，命题取与之等价且更直接的
  真命题：在题设条件下平方级数必然收敛；
- 级数收敛用 Mathlib 的 `Summable` 表示（对实数列即无条件/绝对可和）；
  在 $a_n<0$ 最终成立时它与通常的部分和收敛一致。
-/

/-- 第 1-1 题（判断为假）：若 $a_n<0$ 对一切 $n>1000$ 成立且
$\sum a_n$ 收敛，则 $\sum a_n^2$ 必收敛。 -/
abbrev p1_1_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ n : ℕ, 1000 < n → a n < 0) →
    Summable a →
    Summable (fun n : ℕ => (a n) ^ 2)

end

end awesome_exams.ma127.midterm.y2019_spring.p1_1
