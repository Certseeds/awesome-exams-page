module

public import awesome_exams.ma117.final.y2021_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2021_fall.p4

@[expose] public section

/-!
# MA117 2021 秋 期末 第 4 题（计算题）

原题面：求解一阶线性微分方程
$$xy'-y=2x\ln x,\qquad x>0.$$

答案：$y=x\ln^2x+Cx$（$C$ 为任意实常数）。

命题 `p4_stmt` 两部分：
1. 对任意常数 $C$，函数 $x\mapsto x\ln^2x+Cx$ 在 $(0,+\infty)$ 上满足方程；
2. 反之，任何在 $(0,+\infty)$ 上满足方程的可导函数 $y$ 都具有该形式，
   即存在常数 $C$ 使 $y(x)=x\ln^2x+Cx$ 对所有 $x>0$ 成立。
-/

/-- 第 4 题：通解为 $y=x\ln^2x+Cx$。 -/
abbrev p4_stmt : Prop :=
  (∀ C : ℝ, IsSolution4 (p4Family C)) ∧
    ∀ y : ℝ → ℝ, IsSolution4 y →
      ∃ C : ℝ, ∀ x : ℝ, 0 < x → y x = p4Family C x

end

end awesome_exams.ma117.final.y2021_fall.p4
