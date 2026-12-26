module

public import awesome_exams.ma127.midterm.y2019_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_2

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-2

原题面：设幂级数 $\sum_{n=1}^{\infty}a_n(x-1)^n$ 在 $x=0$ 处收敛，
在 $x=2$ 处发散，则该级数的收敛区间为 $[0,2)$。

答案：**对**。由在 $x=0$（距中心 $1$）收敛得半径 $R\ge1$，
由在 $x=2$（距中心 $1$）发散得 $R\le1$，故 $R=1$；
再由端点 $x=0$ 收敛、$x=2$ 发散及幂级数在 $|x-1|<R$ 内绝对收敛、
在 $|x-1|>R$ 处发散，收敛点集恰为 $[0,2)$。

形式化约定：
- `series12 a x` 见 `defs.lean`，表示级数在 $x$ 处收敛
  （`SummationFilter.conditional ℕ`）；
- 条件“在 $x=0$ 收敛、在 $x=2$ 发散”分别写成 `series12 a 0`
  与 `¬ series12 a 2`（注意 $0-1=-1$、$2-1=1$）；
- “收敛区间”取收敛点集口径，命题断言收敛点集恰为 $[0,2)$。
-/

/-- 第 1-2 题（判断为真）：若幂级数在 $x=0$ 收敛、在 $x=2$ 发散，
则其收敛点集为 $[0,2)$。 -/
abbrev p1_2_stmt : Prop :=
  ∀ a : ℕ → ℝ,
    series12 a 0 →
    ¬ series12 a 2 →
    ∀ x : ℝ, series12 a x ↔ 0 ≤ x ∧ x < 2

end

end awesome_exams.ma127.midterm.y2019_spring.p1_2
