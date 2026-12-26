module

public import awesome_exams.ma102a.midterm.y2021_spring.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma102a.midterm.y2021_spring.p4

@[expose] public section

/-- 第 4-1 题：求 $E$ 的内部 $E^\circ = E$、闭包 $\bar E$（闭单位圆盘）与
边界 $\partial E$（线段 $[0,1)\times\{0\}$ 与单位圆周的并）。 -/
abbrev p4_1_stmt : Prop :=
  interior E1 = E1 ∧
    closure E1 = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    frontier E1 = {p : ℝ × ℝ |
      (0 ≤ p.1 ∧ p.1 < 1 ∧ p.2 = 0) ∨ p.1 ^ 2 + p.2 ^ 2 = 1}

/-- 第 4-2 题：求 $E$ 的内部 $E^\circ = \varnothing$、闭包与边界
$\bar E = \partial E = [-1,1]\times[-1,1]$。 -/
abbrev p4_2_stmt : Prop :=
  interior E2 = ∅ ∧
    closure E2 = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1} ∧
    frontier E2 = {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2| ≤ 1}

/-- 第 4 题总命题：`4-1` 与 `4-2` 的合取。 -/
abbrev p4_stmt : Prop :=
  p4_1_stmt ∧ p4_2_stmt

end

end awesome_exams.ma102a.midterm.y2021_spring.p4
