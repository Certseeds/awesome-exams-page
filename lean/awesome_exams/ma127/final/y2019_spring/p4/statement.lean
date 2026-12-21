module

public import awesome_exams.ma127.final.y2019_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p4

@[expose] public section

/-!
# MA127 2019 春 期末 第 4 题（幂级数收敛区间与绝对/条件收敛）

原题面：
- 4-1：求级数
  $$\sum_{n=2}^{\infty}\frac{(-1)^n(x-1)^{2n+1}}
    {\sqrt{n+9012}\,\ln n}$$
  的收敛区间；
- 4-2：$x$ 取哪些值时上述级数绝对收敛，取哪些值时条件收敛？

结论：
- 令 $t=x-1$，则 $|a_n(x)|^{1/n}\to t^2$，故 $|t|<1$ 即 $x\in(0,2)$
  时绝对收敛；$|t|>1$ 时通项不趋于 $0$，发散；
- 端点 $x=0$ 与 $x=2$ 处通项分别为
  $\dfrac{(-1)^{n+1}}{\sqrt{n+9012}\ln n}$ 与
  $\dfrac{(-1)^n}{\sqrt{n+9012}\ln n}$；其绝对值
  $\dfrac{1}{\sqrt{n+9012}\ln n}$ 单调递减趋于 $0$，由莱布尼茨判别法
  级数收敛，但绝对值级数发散（与 $\sum 1/n$ 比较），故两端点均条件收敛；
- 因此收敛点集为闭区间 $[0,2]$；绝对收敛于 $(0,2)$，条件收敛于
  $\{0,2\}$，其余发散。

形式化约定与说明：
- `series4 x`、`absSeries4 x` 定义在 `defs.lean`：前者按通常部分和极限语义
  `Summable (fun n => term4 x (n + 2)) (SummationFilter.conditional ℕ)`，
  后者为绝对可和 `Summable (fun n => |term4 x (n + 2)|)`；
- 参考答案 4-1 先按根值判别法写出 $x\in(0,2)$，随后又检验端点 $x=0,2$
  条件收敛；按“收敛区间即收敛点集”的标准口径，`p4_1_stmt` 取 $[0,2]$；
  `p4_2_stmt` 则给出绝对收敛集与条件收敛集的完整刻画；
- `p4_stmt` 为两小问的合取。
-/

/-- 第 4-1 题：级数的收敛点集（收敛区间）为 $[0,2]$。 -/
abbrev p4_1_stmt : Prop :=
  ∀ x : ℝ, series4 x ↔ 0 ≤ x ∧ x ≤ 2

/-- 第 4-2 题：绝对收敛当且仅当 $0<x<2$；条件收敛当且仅当 $x=0$ 或 $x=2$。 -/
abbrev p4_2_stmt : Prop :=
  (∀ x : ℝ, absSeries4 x ↔ 0 < x ∧ x < 2) ∧
  (∀ x : ℝ, (series4 x ∧ ¬ absSeries4 x) ↔ x = 0 ∨ x = 2)

/-- 第 4 题总命题：4-1 与 4-2 的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma127.final.y2019_spring.p4
