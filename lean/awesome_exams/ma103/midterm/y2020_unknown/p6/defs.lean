module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p6

open scoped Matrix

@[expose] public section

/-- 反例中的对称矩阵 `A = !![0, 1; 1, 0]`，满足 `Aᵀ = A`。 -/
def matA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1;
     1, 0]

/-- 反例中的对称矩阵 `B = !![1, 0; 0, 2]`，满足 `Bᵀ = B`。 -/
def matB : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, 2]

end

end awesome_exams.ma103.midterm.y2020_unknown.p6
