module

public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p7

open scoped Matrix

@[expose] public section

/-- 方阵 `A` 反对称：`Aᵀ = -A`。 -/
def IsSkewSymm {K : Type*} [Neg K] {n : Type*} (A : Matrix n n K) : Prop :=
  Aᵀ = -A

end

end awesome_exams.ma107.final.y2020_fall.p7
