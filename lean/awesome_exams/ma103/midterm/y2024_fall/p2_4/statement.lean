module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_4

@[expose] public section

/-!
# MA103 2024 秋期中 填空题 2-4

题面：设 `A` 为 `2024 × 2025` 实矩阵，`dim N(A) = 11`，求 `dim N(Aᵀ)`。
由秩-零化度定理：
- `rank A = 2025 - dim N(A) = 2025 - 11 = 2014`；
- 转置不改变秩，故 `rank Aᵀ = rank A = 2014`；
- `Aᵀ` 为 `2025 × 2024` 矩阵，定义域维数为 `2024`，
  因此 `dim N(Aᵀ) = 2024 - rank Aᵀ = 2024 - 2014 = 10`。
-/

/-- 2-4 题：`A` 为 `2024 × 2025` 矩阵且零空间维数为 `11` 时，`Aᵀ` 零空间维数为 `10`。 -/
abbrev p2_4_stmt : Prop :=
  ∀ A : Matrix (Fin 2024) (Fin 2025) ℝ,
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 11 →
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A.transpose)) = 10

end

end awesome_exams.ma103.midterm.y2024_fall.p2_4
