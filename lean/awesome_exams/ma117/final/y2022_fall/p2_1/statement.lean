module

public import awesome_exams.ma117.final.y2022_fall.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2022_fall.p2_1

@[expose] public section

/-!
# MA117 2022 秋 期末 第 2-1 题（填空题）

原题面：方程 $x^3-4x^2+x+1=0$ 的实根个数为 $\underline{\quad\quad\quad}$。

答案：3。

命题 `p2_1_stmt` 断言存在三个严格递增的实数 $r_1<r_2<r_3$，使得
$p(x)=0$ 当且仅当 $x\in\{r_1,r_2,r_3\}$，即方程恰有 3 个不同实根。
-/

/-- 第 2-1 题：方程 $x^3-4x^2+x+1=0$ 恰有 3 个不同实根。 -/
abbrev p2_1_stmt : Prop :=
  ∃ r1 r2 r3 : ℝ, r1 < r2 ∧ r2 < r3 ∧
    ∀ x : ℝ, poly2_1 x = 0 ↔ x = r1 ∨ x = r2 ∨ x = r3

end

end awesome_exams.ma117.final.y2022_fall.p2_1
