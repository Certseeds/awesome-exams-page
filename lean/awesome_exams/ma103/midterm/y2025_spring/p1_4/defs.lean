module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p1_4

open scoped Matrix

@[expose] public section

/-- 初等矩阵 `E1`（第 3 行加第 1 行的倍加矩阵）。 -/
noncomputable def matE1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 1, 0;
     1, 0, 1]

/-- 初等矩阵 `E2`（交换第 1、2 行或列的对换矩阵）。 -/
noncomputable def matE2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     1, 0, 0;
     0, 0, 1]

/-- 被作用的 `3 × 3` 矩阵 `M0`。 -/
noncomputable def matM0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 3;
     4, 5, 6;
     7, 8, 9]

end

end awesome_exams.ma103.midterm.y2025_spring.p1_4
