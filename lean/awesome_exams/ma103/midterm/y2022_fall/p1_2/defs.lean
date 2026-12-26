module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_2

@[expose] public section

/-- 选项 (A) 的 `2 × 3` 矩阵（非方阵，不是初等矩阵的乘积）。 -/
noncomputable def matA : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 2, 3; 0, 4, 2]

/-- 选项 (B) 的 `3 × 3` 矩阵 `[[1, 2, 0], [0, -1, 3], [0, 0, 2]]`。 -/
noncomputable def matB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 0; 0, -1, 3; 0, 0, 2]

/-- 选项 (C) 的 `3 × 3` 矩阵 `[[1, 0, 1], [1, 0, 1], [0, 1, 0]]`。 -/
noncomputable def matC : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 1, 0, 1; 0, 1, 0]

/-- 选项 (D) 的 `3 × 3` 矩阵 `[[-3, 2, 7], [-1, 2, 3], [0, -2, -1]]`。 -/
noncomputable def matD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3, 2, 7; -1, 2, 3; 0, -2, -1]

end

end awesome_exams.ma103.midterm.y2022_fall.p1_2
