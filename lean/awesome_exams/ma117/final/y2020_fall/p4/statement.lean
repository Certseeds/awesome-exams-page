module

public import awesome_exams.ma117.final.y2020_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p4

@[expose] public section

/-!
# MA117 2020 秋 期末 第 4 题（计算题）

原题面：求微分方程
$$xy'+(x-2)y=3x^3e^{-x},\quad x>0,$$
满足 $y(1)=0$ 的特解。

答案：$y=3x^2(x-1)e^{-x}$。

命题 `p4_stmt` 包含两部分：
1. `p4Sol`（即 $3x^2(x-1)e^{-x}$）在 $(0,+\infty)$ 上满足方程与初值 $y(1)=0$；
2. 唯一性：任何在 $(0,+\infty)$ 上满足方程与初值 $y(1)=0$ 的可导函数都与 `p4Sol` 相等。
-/

/-- 第 4 题：特解为 $y=3x^2(x-1)e^{-x}$，且在 $(0,+\infty)$ 上满足题设方程与
初值 $y(1)=0$ 的解唯一。 -/
abbrev p4_stmt : Prop :=
  IsSolution4 p4Sol ∧
    ∀ y : ℝ → ℝ, IsSolution4 y → ∀ x : ℝ, 0 < x → y x = p4Sol x

end

end awesome_exams.ma117.final.y2020_fall.p4
