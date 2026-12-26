module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_3

@[expose] public section

/-!
# MA127 2019 春 期中 选择题 2-3

原题面：设 $0\le a_n\le\frac1n$（$n=1,2,\cdots$），
下列哪个级数必收敛？
(A) $\sum a_n$；(B) $\sum(-1)^n a_n$；
(C) $\sum\sqrt{a_n}$；(D) $\sum(-1)^n a_n^2$。

答案：**(D)**。由 $0\le a_n^2\le\frac1{n^2}$ 及
$\sum\frac1{n^2}$ 收敛，得 $\sum a_n^2$ 收敛，
从而 $\sum(-1)^n a_n^2$ 绝对收敛（亦即收敛）。
(A)(B)(C) 均不必收敛（如 $a_n=1/n$ 使 (A) 发散，
取 $a_n$ 为稀疏的 $1/n$ 使 (B) 发散；$a_n=1/n$ 使
$\sum 1/\sqrt n$ 发散）。

形式化约定：
- 数列用 `a : ℕ → ℝ`，`a n` 对应题面 $a_n$；假设从 $n\ge1$ 写起；
- 结论按绝对可和 `Summable ...` 表述（非负项级数）；
  因 $\sum a_n^2$ 绝对收敛，交错级数自然也收敛。
-/

/-- 第 2-3 题（正确选项 D）：若 $0\le a_n\le1/n$，则
$\sum(-1)^n a_n^2$ 收敛。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n → 0 ≤ a n ∧ a n ≤ 1 / (n : ℝ)) →
    Summable (fun n : ℕ => (-1 : ℝ) ^ n * (a n) ^ 2)

end

end awesome_exams.ma127.midterm.y2019_spring.p2_3
