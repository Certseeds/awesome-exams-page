module

public import awesome_exams.ma127.midterm.y2018_spring_2.p2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring_2.p2

@[expose] public section

/-!
# MA127 2018 春 期中（第 2 套）第二题

原题面：对幂级数
$$\sum_{n=1}^{\infty}(-1)^n\frac{x^n}{\sqrt{n^2+3}}$$
2-1 求收敛半径与收敛区间；2-2 对哪些 $x$ 该级数绝对收敛、对哪些 $x$ 条件收敛？

答案：
- 2-1：比值判别法给出
  $$\left|\frac{a_{n+1}(x)}{a_n(x)}\right|\to |x|,$$
  故收敛半径 $R=1$。端点 $x=1$ 处级数为交错级数
  $\sum(-1)^n/\sqrt{n^2+3}$，通项绝对值单调趋于 $0$，由交错级数判别法收敛；
  $x=-1$ 处级数为 $\sum 1/\sqrt{n^2+3}$，与 $\sum 1/n$ 同阶而发散。
  故收敛区间（收敛点集）为 $(-1,1]$。
- 2-2：$|x|<1$ 时绝对收敛（与几何级数比较）；$x=1$ 处条件收敛
  （原级数收敛而绝对值级数 $\sum 1/\sqrt{n^2+3}$ 发散）；$x=-1$ 及 $|x|>1$ 时发散。

形式化约定：
- `term2`、`series2`（部分和收敛）、`absSeries2`（绝对收敛）见 `defs.lean`；
- `p2_1_stmt` 断言收敛点集恰为 $(-1,1]$（由此收敛半径为 $1$）；
- `p2_2_stmt` 断言绝对收敛集为 $(-1,1)$，条件收敛集为 $\{1\}$；
- `p2_stmt` 为两问的合取。
-/

/-- 2-1 题：幂级数的收敛点集（收敛区间）为 $(-1,1]$，从而收敛半径为 $1$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ x : ℝ, series2 x ↔ -1 < x ∧ x ≤ 1

/-- 2-2 题：绝对收敛当且仅当 $-1<x<1$；条件收敛当且仅当 $x=1$。 -/
abbrev p2_2_stmt : Prop :=
  (∀ x : ℝ, absSeries2 x ↔ -1 < x ∧ x < 1) ∧
    (∀ x : ℝ, (series2 x ∧ ¬ absSeries2 x) ↔ x = 1)

/-- 第二题总命题：2-1 与 2-2 的合取。 -/
abbrev p2_stmt : Prop :=
  p2_1_stmt ∧ p2_2_stmt

end

end awesome_exams.ma127.midterm.y2018_spring_2.p2
