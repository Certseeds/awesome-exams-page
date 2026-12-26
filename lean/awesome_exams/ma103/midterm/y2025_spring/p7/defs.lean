module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p7

@[expose] public section

/-!
# MA103 2025 春期中 第七大题：定义

定义同时相抵规范形中的两个目标矩阵 `matJ1` 与 `matJ2`（均为 `5 × 6` 实矩阵）。
-/

/-- 矩阵 `A` 的目标规范形：仅在 `(0, 0)` 与 `(1, 1)` 处为 `1`。 -/
def matJ1 : Matrix (Fin 5) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

/-- 矩阵 `B` 的目标规范形：仅在 `(2, 3)`、`(3, 4)`、`(4, 5)` 处为 `1`。 -/
def matJ2 : Matrix (Fin 5) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

end

end awesome_exams.ma103.midterm.y2025_spring.p7
