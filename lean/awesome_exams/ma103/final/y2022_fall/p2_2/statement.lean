module

public import awesome_exams.ma103.final.y2022_fall.p2_2.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_2

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-2

矩阵 `A = [[3, 2], [2, 3], [2, -2]]`。计算 `Aᵀ A = [[17, 8], [8, 17]]`，
其特征值为 `25` 与 `9`，故奇异值为 `5` 与 `3`。

命题断言奇异值的无序对恰为 `{3, 5}`。
-/

/-- 2-2 题：`A` 的奇异值恰好是 `5` 和 `3`（允许次序互换）。 -/
abbrev p2_2_stmt : Prop :=
  AreSingularValues matA ![5, 3] ∧
    ∀ s : Fin 2 → ℝ,
      AreSingularValues matA s ↔
        (s 0 = 5 ∧ s 1 = 3) ∨ (s 0 = 3 ∧ s 1 = 5)

end

end awesome_exams.ma103.final.y2022_fall.p2_2
