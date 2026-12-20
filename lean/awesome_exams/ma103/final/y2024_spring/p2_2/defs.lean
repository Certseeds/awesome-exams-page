module

import Mathlib.Tactic.Linter.Header -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_2

@[expose] public section

/-!
# MA103 2024 春 期末 2-2

本题题面只涉及任意 $n \times n$ 实矩阵 $A, B$ 及其行列式与逆矩阵，
无额外需要抽象的定义；命题直接使用 Mathlib 的 `Matrix.det` 与矩阵求逆 `A⁻¹`。
-/

end

end awesome_exams.ma103.final.y2024_spring.p2_2
