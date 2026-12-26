module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2025_spring.p1_4

@[expose] public section

/-!
# MA127 2025 春 期中 选择题 1-4

原题面：下列叙述中哪一个一定是正确的？
(A) 如果幂级数 $\sum_{n=0}^{\infty}a_nx^n$ 在 $x=1$ 处收敛，
那么级数 $\sum_{n=0}^{\infty}na_n$ 收敛；
(B) 如果幂级数 $\sum_{n=0}^{\infty}a_n(x-1)^n$ 在 $x=-2$ 处收敛，
那么该级数在 $x=2$ 处也收敛；
(C) 如果幂级数 $\sum_{n=0}^{\infty}a_nx^n$ 的收敛域为 $(-R,R)$，
那么幂级数 $\sum_{n=0}^{\infty}\frac{a_nx^{n+1}}{n+1}$ 的收敛域也为 $(-R,R)$；
(D) 如果极限 $\lim_{n\to\infty}\left|\frac{a_{n+1}}{a_n}\right|$ 不存在，
那么幂级数 $\sum_{n=0}^{\infty}a_nx^n$ 的收敛半径为 $0$。

答案：**(B)**（无答案文件，主代理演算核定）。
中心 $x=1$ 的幂级数在 $x=-2$ 处收敛意味着收敛半径 $R\ge3$；
于是 $x=2$ 满足 $|2-1|=1<3$，级数在 $x=2$ 处绝对收敛。
其余选项的反例：A 取 $a_n=(-1)^n/n$ 时 $\sum na_n$ 发散；
C 在端点处敛散性可改变；D 比值极限不存在时 $R$ 可以有限非零。

形式化约定：
- 命题直接断言 (B) 的蕴含：对任意实数列 $a:\mathbb N\to\mathbb R$，
  若 $\sum a_n(-3)^n$ 按通常部分和语义收敛，则 $\sum a_n$ 可和
  （实数列的无条件可和等价于绝对收敛）；
- 仅对正确选项 (B) 编码命题，其余选项的反例不形式化。
-/

/-- 第 1-4 题（正确选项 B）：若幂级数 $\sum a_n(x-1)^n$ 在 $x=-2$
处收敛，则它在 $x=2$ 处收敛，即 $\sum a_n$ 可和。 -/
abbrev p1_4_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    Summable (fun n : ℕ => a n * (-3 : ℝ) ^ n)
        (SummationFilter.conditional ℕ) →
      Summable (fun n : ℕ => a n)

end

end awesome_exams.ma127.midterm.y2025_spring.p1_4
