module

public import awesome_exams.ma127.midterm.y2024_spring.p8.defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p8

@[expose] public section

/-!
# MA127 2024 春 期中 第八题

原题面：求
$$\sum_{n=1}^{\infty}\frac{1}{3^n+(-2)^n}\cdot\frac{x^n}{n}$$
的收敛域。

答案：$[-3,3)$。
- $3^n+(-2)^n=3^n\bigl(1+(-2/3)^n\bigr)$，由根值判别法
  $|a_n|^{1/n}\to1/3$，收敛半径 $R=3$；
- $|x|<3$ 时绝对收敛；
- $x=3$ 时通项 $\sim1/n$，级数发散；
- $x=-3$ 时通项
  $\frac{(-1)^{n+1}}{(n+1)(1+(-2/3)^{n+1})}
   =\frac{(-1)^{n+1}}{n+1}+O\bigl((2/3)^{n+1}/(n+1)\bigr)$，
  由 Leibniz 判别法与绝对收敛的扰动知级数条件收敛。

形式化约定：
- `term8` 见 `defs.lean`；
- 命题断言：对一切实数 $x$，级数按通常部分和意义收敛当且仅当
  $-3\le x<3$（即收敛域为 $[-3,3)$）。
-/

/-- 第 8 题：幂级数 $\sum_{n\ge1}\frac{x^n}{n(3^n+(-2)^n)}$ 的收敛域为
$[-3,3)$。 -/
abbrev p8_stmt : Prop :=
  ∀ x : ℝ,
    Summable (fun n : ℕ => term8 x n) (SummationFilter.conditional ℕ) ↔
      (-3 : ℝ) ≤ x ∧ x < 3

end

end awesome_exams.ma127.midterm.y2024_spring.p8
