module

public import awesome_exams.ma111.final.y2024_spring.p8.statement

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p8_123

@[expose] public section

/-- 2024 春期末 第 8 题（8-1、8-2、8-3）合取：`d=2` 显式相似到 Jordan 形、
递推序列显式公式、次数 ≤ d-1 的零化多项式只有 0。定义见 `p8.defs`，
命题见 `p8.statement`（8-1 至 8-3）。 -/
abbrev p8_123_stmt : Prop :=
  awesome_exams.ma111.final.y2024_spring.p8.p8_1_stmt ∧
    awesome_exams.ma111.final.y2024_spring.p8.p8_2_stmt ∧
      awesome_exams.ma111.final.y2024_spring.p8.p8_3_stmt

end

end awesome_exams.ma111.final.y2024_spring.p8_123
