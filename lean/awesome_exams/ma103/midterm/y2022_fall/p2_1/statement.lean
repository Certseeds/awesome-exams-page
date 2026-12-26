module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p2_1

open scoped Matrix

@[expose] public section

/-!
# MA103 2022 秋期中 填空题 2-1

设 `A` 为 `5 × 8` 实矩阵，若 `dim N(A) = 3`，求 `dim N(Aᵀ)`。

由秩-零化度定理，`rank A = 8 - 3 = 5`，故 `rank(Aᵀ) = 5`；
`Aᵀ` 是 `8 × 5` 矩阵，映射 `ℝ⁵ → ℝ⁸`，故 `dim N(Aᵀ) = 5 - 5 = 0`。
-/

/-- 2-1 题：若 `A` 的零空间维数为 `3`，则 `Aᵀ` 的零空间维数为 `0`。 -/
abbrev p2_1_stmt : Prop :=
  ∀ A : Matrix (Fin 5) (Fin 8) ℝ,
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 3 →
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Aᵀ)) = 0

end

end awesome_exams.ma103.midterm.y2022_fall.p2_1
