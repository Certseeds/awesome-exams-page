module

public import awesome_exams.ma117.final.y2020_fall.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2020_fall.p2_1

@[expose] public section

/-!
# MA117 2020 秋 期末 第 2-1 题（填空题）

原题面：函数 $f(x)=x^2$ 有切线 $y=kx-1$，则 $k=\underline{\quad\quad}$ 或
$\underline{\quad\quad}$。

答案：$k=2$ 或 $k=-2$。

命题 `p2_1_stmt` 断言：使 $y=kx-1$ 与 $y=x^2$ 相切的 $k$ 恰好为 $2$ 和 $-2$。
-/

/-- 第 2-1 题：$y=kx-1$ 是 $y=x^2$ 的切线当且仅当 $k=2$ 或 $k=-2$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ k : ℝ, HasTangentLine2_1 k ↔ k = 2 ∨ k = -2

end

end awesome_exams.ma117.final.y2020_fall.p2_1
