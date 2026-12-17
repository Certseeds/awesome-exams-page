module

public import awesome_exams.ma111.final.y2024_spring.p6.statement

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p6_12

@[expose] public section

/-- 2024 春期末 第 6 题（6-1、6-2）合取：`2×2` 单位矩阵与旋转矩阵 `A_θ`
（`sin θ ≠ 0`）的全部对数。定义见 `p6.defs`，命题见 `p6.statement`。 -/
abbrev p6_12_stmt : Prop :=
  awesome_exams.ma111.final.y2024_spring.p6.p6_1_stmt ∧
    awesome_exams.ma111.final.y2024_spring.p6.p6_2_stmt

end

end awesome_exams.ma111.final.y2024_spring.p6_12
