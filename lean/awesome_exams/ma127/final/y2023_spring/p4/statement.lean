module

public import awesome_exams.ma127.final.y2023_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p4

@[expose] public section

/-!
# MA127 2023 春 期末 第四题

题面：
(4-1) 求级数
$\sum_{n=2}^{\infty}\frac{(-1)^n(x-1)^{2n+1}}{(n+2023)\ln n}$
的收敛域；
(4-2) $x$ 取哪些值时上述级数绝对收敛，取哪些值时条件收敛。

独立计算：令 $u_n(x)$ 为题给通项，则
$|u_n|=|x-1|^{2n+1}/((n+2023)\ln n)$，相邻项绝对值之比趋于 $|x-1|^2$。
故 $|x-1|<1$（即 $0<x<2$）时绝对收敛；$|x-1|>1$ 时通项不趋于零，
发散。端点 $x=0,2$ 时绝对值为 $1/((n+2023)\ln n)$，
其级数发散（与 $\sum 1/(n\ln n)$ 比较）；但原级数在两端均为
Leibniz 型交错级数，通项绝对值单调减趋于 $0$，故条件收敛。
综上收敛域为 $[0,2]$，在 $(0,2)$ 绝对收敛，在 $x=0$ 与 $x=2$ 条件收敛。
-/

/-- 4-1 题：级数的收敛域为 $[0,2]$。 -/
abbrev p4_1_stmt : Prop :=
  ∀ x : ℝ, convergesAt4 x ↔ x ∈ Set.Icc (0 : ℝ) 2

/-- 4-2 题：级数在 $(0,2)$ 绝对收敛，在 $x=0$ 与 $x=2$ 条件收敛。 -/
abbrev p4_2_stmt : Prop :=
  (∀ x : ℝ, absolutelyConvergesAt4 x ↔ x ∈ Set.Ioo (0 : ℝ) 2) ∧
    (∀ x : ℝ, conditionallyConvergesAt4 x ↔ x = 0 ∨ x = 2)

/-- 第四题：两小问的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma127.final.y2023_spring.p4
