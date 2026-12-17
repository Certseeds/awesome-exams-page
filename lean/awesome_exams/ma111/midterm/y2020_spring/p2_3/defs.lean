module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_3

@[expose] public section

/-- 第 2 题 (2-3) 中含参数 $a \in \mathbb{C}$ 的复矩阵
$A(a) = \begin{pmatrix} 1 & a \\ 0 & 2 \end{pmatrix}$。 -/
def matA (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, a; 0, 2]

/-- 复 $2 \times 2$ 矩阵 `A` 在 $\mathbb{C}$ 上可对角化：
存在可逆矩阵 `P` 与对角矩阵 `diag d`（`d : Fin 2 → ℂ`），
使得 `A * P = P * diag d`；由于 `P` 可逆，这等价于
`P⁻¹ * A * P = diag d` 为对角矩阵。 -/
def IsDiagonalizable (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
    P.det ≠ 0 ∧ A * P = P * Matrix.diagonal d

end

end awesome_exams.ma111.midterm.y2020_spring.p2_3
