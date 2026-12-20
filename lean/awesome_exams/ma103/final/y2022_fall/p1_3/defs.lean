module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_3

open scoped Matrix

@[expose] public section

/-- 实 `n × n` 矩阵 `Q` 是正交矩阵：`Qᵀ * Q = 1`。 -/
def IsOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Qᵀ * Q = 1

end

end awesome_exams.ma103.final.y2022_fall.p1_3
