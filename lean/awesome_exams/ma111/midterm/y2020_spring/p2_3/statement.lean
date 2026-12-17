module

public import awesome_exams.ma111.midterm.y2020_spring.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_3

@[expose] public section

/-- 第 2 题 (2-3)（判断题，答案“错”）：题面断言
“对任意 $a \in \mathbb{C}$，复矩阵 $A(a) = \begin{pmatrix} 1 & a \\ 0 & 2 \end{pmatrix}$
在 $\mathbb{C}$ 上可对角化当且仅当 $a = 0$”。该断言为假，
即并非对所有 $a \in \mathbb{C}$ 都有 `IsDiagonalizable (matA a) ↔ a = 0`。 -/
abbrev p2_3_stmt : Prop :=
  ¬ (∀ a : ℂ, IsDiagonalizable (matA a) ↔ a = 0)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_3
