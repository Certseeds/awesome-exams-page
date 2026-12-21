module

public import awesome_exams.ma127.final.y2020_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p6

@[expose] public section

/-!
# MA127 2020 春 期末 第 6 题

原题面：求幂级数
$\sum_{n=0}^{\infty}\dfrac{2^n}{\ln(n+2)}x^n$
的收敛区间。

答案：$\left[-\dfrac12,\dfrac12\right)$。

计算：由根值判别法
$\lim_{n\to\infty}\sqrt[n]{2^n/\ln(n+2)}=2$，故收敛半径 $R=\frac12$。
在 $x=\frac12$ 处级数为 $\sum_{n\ge0}\frac1{\ln(n+2)}$，因
$\frac1{\ln(n+2)}\ge\frac1{n+2}$ 而发散；
在 $x=-\frac12$ 处级数为交错级数 $\sum_{n\ge0}\frac{(-1)^n}{\ln(n+2)}$，
通项单调趋于 $0$，由交错级数判别法收敛（条件收敛）。
故收敛区间为 $[-1/2,1/2)$。

命题断言：对实数 $x$，级数按通常部分和意义收敛当且仅当
$-\frac12\le x<\frac12$。注意左端点 $x=-\frac12$ 处只是条件收敛，
故使用 `SummationFilter.conditional ℕ` 而非无条件可和。
-/

/-- 第 6 题：幂级数 $\sum_{n=0}^\infty\frac{2^n}{\ln(n+2)}x^n$ 的收敛区间
为 $[-1/2,1/2)$。 -/
abbrev p6_stmt : Prop :=
  ∀ x : ℝ,
    convergesAt6 x ↔
      (-((1 : ℝ) / 2) ≤ x ∧ x < (1 : ℝ) / 2)

end

end awesome_exams.ma127.final.y2020_spring.p6
