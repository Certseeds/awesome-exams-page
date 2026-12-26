module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p2_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第二大题 (2)

设 `A` 为 `3 × 4` 实矩阵，且 `dim N(A) = 2`，求 `dim N(Aᵀ)`。

`A` 有 4 列，`dim N(A) = 2` 推出 `rank A = 4 - 2 = 2`；
`Aᵀ` 为 `4 × 3` 矩阵，`rank(Aᵀ) = rank A = 2`，
故 `dim N(Aᵀ) = 3 - rank(Aᵀ) = 1`。
零空间用 `LinearMap.ker (Matrix.mulVecLin A)` 表示，维数用 `Module.finrank` 表示。
-/

/-- 第二大题 (2)：若 `3 × 4` 矩阵 `A` 的零空间维数为 `2`，则 `Aᵀ` 的零空间维数为 `1`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 4) ℝ,
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 2 →
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Aᵀ)) = 1

end

end awesome_exams.ma103.midterm.y2020_unknown.p2_2
