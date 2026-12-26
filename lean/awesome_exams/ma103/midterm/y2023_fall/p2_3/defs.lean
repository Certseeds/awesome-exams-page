module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_3

open scoped Matrix

@[expose] public section

/-- 含参数 `a` 的 `4 × 4` 实矩阵：对角元为 `a`，其余元素均为 `1`。 -/
noncomputable def matA (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 1, 1, 1;
     1, a, 1, 1;
     1, 1, a, 1;
     1, 1, 1, a]

end

end awesome_exams.ma103.midterm.y2023_fall.p2_3
