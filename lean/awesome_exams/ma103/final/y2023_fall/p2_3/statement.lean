module

public import awesome_exams.ma103.final.y2023_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_3

open scoped Matrix

@[expose] public section

/-- 第 2-3 题：矩阵幂 $A^{2024}$ 等于给定的上三角块矩阵。 -/
abbrev p2_3_stmt : Prop :=
  matA ^ 2024 = matA2024

end

end awesome_exams.ma103.final.y2023_fall.p2_3
