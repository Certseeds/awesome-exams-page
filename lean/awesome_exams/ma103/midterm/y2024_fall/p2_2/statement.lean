module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p2_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 秋期中 填空题 2-2

题面：设 `A = [[1, 2, 3], [2, -1, 1], [3, 1, 3]]`，求 `A` 的 LDU 分解中的 `L`。
消元得乘子 `l₂₁ = 2`、`l₃₁ = 3`，第二行化为 `[0, -5, -5]` 后再以乘子
`l₃₂ = 1` 消元得 `[0, 0, -1]`，故 `L` 唯一（单位下三角）：
`L = [[1, 0, 0], [2, 1, 0], [3, 1, 1]]`，`D = diag(1, -5, -1)`，
`U = [[1, 2, 3], [0, 1, 1], [0, 0, 1]]` 满足 `L * D * U = A`。
-/

/-- 原矩阵 `A`。 -/
noncomputable def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 3;
     2, -1, 1;
     3, 1, 3]

/-- LDU 分解中的单位下三角矩阵 `L`。 -/
noncomputable def matL : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     2, 1, 0;
     3, 1, 1]

/-- LDU 分解中的对角矩阵 `D`。 -/
noncomputable def matD : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, -5, 0;
     0, 0, -1]

/-- LDU 分解中的单位上三角矩阵 `U`。 -/
noncomputable def matU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 3;
     0, 1, 1;
     0, 0, 1]

/-- 2-2 题：`matL, matD, matU` 给出 `matA` 的 LDU 分解（`L` 唯一确定）。 -/
abbrev p2_2_stmt : Prop :=
  matL * matD * matU = matA ∧
    (∀ i : Fin 3, matL i i = 1) ∧
    (∀ i j : Fin 3, i.val < j.val → matL i j = 0) ∧
    (∀ i j : Fin 3, j.val < i.val → matU i j = 0) ∧
    (∀ i : Fin 3, matU i i = 1) ∧
    (∀ i j : Fin 3, i ≠ j → matD i j = 0)

end

end awesome_exams.ma103.midterm.y2024_fall.p2_2
