module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p2_3

open scoped Matrix

@[expose] public section

/-- 题目给定的 `4 × 3` 实矩阵 `A`。 -/
noncomputable def matA : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 2, 3;
     2, 4, 6;
     3, 8, 7;
     5, 12, 13]

/-- 零空间 `N(A)` 的一组基向量族（仅含向量 `(-5, 1, 1)`）。 -/
noncomputable def basisVec : Fin 1 → (Fin 3 → ℝ) :=
  ![![-5, 1, 1]]

end

end awesome_exams.ma103.midterm.y2025_spring.p2_3
