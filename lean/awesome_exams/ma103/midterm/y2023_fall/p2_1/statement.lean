module

public import awesome_exams.ma103.midterm.y2023_fall.p2_1.defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2023 秋期中 填空题 2-1

求 `7 × 7` 实反对称矩阵全体构成的子空间 `W` 的维数。
-/

/-- 2-1 题：反对称矩阵子空间 `W` 的维数为 `21`。 -/
abbrev p2_1_stmt : Prop := Module.finrank ℝ W = 21

end

end awesome_exams.ma103.midterm.y2023_fall.p2_1
