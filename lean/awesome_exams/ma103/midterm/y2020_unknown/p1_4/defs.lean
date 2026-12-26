module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_4

open scoped Matrix

@[expose] public section

/-- 1-(4) 题中的 `3 × 3` 实矩阵 `A(t)`。 -/
def A (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 2, 3; -3, 6, 8; 2, -4, t]

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_4
