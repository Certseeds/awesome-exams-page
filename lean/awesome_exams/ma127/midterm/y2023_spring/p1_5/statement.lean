module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p1_5

@[expose] public section

/-!
# MA127 2023 春 期中 选择题 1-5

原题面：若 $\sum_{n=1}^\infty a_nx^n$ 在 $x=-2$ 处收敛，则
(A) $\sum a_n2^n$ 收敛；(B) $\sum a_n2^n$ 发散；
(C) $\sum na_n$ 收敛；(D) $\sum na_n$ 发散。

答案：**(C)**。级数在 $x=-2$ 收敛说明收敛半径 $R\ge2$，
故 $|x|<2$ 时 $\sum a_nx^n$ 绝对收敛，其逐项求导级数
$\sum na_nx^{n-1}$ 在 $|x|<2$ 也绝对收敛；取 $x=1$ 得
$\sum na_n$ 收敛。(A)、(B) 中 $x=2$ 是收敛区间端点，
可能收敛也可能发散；(D) 与 (C) 相反。

形式化约定：
- 假设“在 $x=-2$ 收敛”用 `Summable ... (SummationFilter.conditional ℕ)`
  表示按自然顺序部分和收敛；
- 结论 $\sum na_n$ 收敛用绝对可和 `Summable` 表示
  （因在 $x=1$ 处 $|1|<2$ 属于收敛半径内部，绝对收敛）；
- 下标从 $n=1$ 起，用 `a (n + 1)` 与 `(n + 1)` 平移表示。
-/

/-- 第 1-5 题（正确选项 C）：若 $\sum_{n\ge1}a_n(-2)^n$ 收敛，
则 $\sum_{n\ge1}na_n$ 收敛。 -/
abbrev p1_5_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    Summable (fun n : ℕ => a (n + 1) * (-2 : ℝ) ^ (n + 1))
      (SummationFilter.conditional ℕ) →
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * a (n + 1))

end

end awesome_exams.ma127.midterm.y2023_spring.p1_5
