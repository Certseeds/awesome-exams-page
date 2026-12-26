module

public import awesome_exams.ma103.midterm.y2020_unknown.p2_3.defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_3

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第二大题 (3)

设 `A = [[1, 0, 0], [a, 1, 0], [b, c, 1]]`，求 `A⁻¹`。

直接验证 `A` 与 `[[1, 0, 0], [-a, 1, 0], [a * c - b, -c, 1]]` 相乘为单位矩阵即可。
-/

/-- 第二大题 (3)：`A⁻¹ = [[1, 0, 0], [-a, 1, 0], [a * c - b, -c, 1]]`。 -/
abbrev p2_3_stmt : Prop :=
  ∀ a b c : ℝ,
    (matA a b c)⁻¹ = !![1, 0, 0; -a, 1, 0; a * c - b, -c, 1]

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_3
