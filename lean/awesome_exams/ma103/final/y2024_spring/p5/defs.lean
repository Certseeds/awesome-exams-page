module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-- 第 5 题给定的 $3 \times 2$ 实矩阵
$A = \begin{pmatrix} 1 & 1 \\ 2 & 3 \\ 4 & 5 \end{pmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 1; 2, 3; 4, 5]

/-- 投影矩阵 $P = A(A^{\top} A)^{-1} A^{\top}$。 -/
noncomputable def matP : Matrix (Fin 3) (Fin 3) ℝ :=
  matA * (matAᵀ * matA)⁻¹ * matAᵀ

/-- $A$ 的第一列向量 $(1, 2, 4)^{\top}$。 -/
def vec1 : Fin 3 → ℝ := ![1, 2, 4]

/-- $A$ 的第二列向量 $(1, 3, 5)^{\top}$。 -/
def vec2 : Fin 3 → ℝ := ![1, 3, 5]

/-- 与 $A$ 的列空间正交的有理向量 $(-2, -1, 1)^{\top}$。 -/
def vec0 : Fin 3 → ℝ := ![-2, -1, 1]

/-- 以 `vec1`、`vec2`、`vec0` 为列向量的 $3 \times 3$ 实矩阵。 -/
def basisMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, -2; 2, 3, -1; 4, 5, 1]

/-- 实数方阵可对角化：存在可逆实矩阵 $P$ 与对角矩阵 $D$ 使 $P^{-1} M P = D$。 -/
def IsDiagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℝ), IsUnit P ∧
    ∃ d : Fin n → ℝ, P⁻¹ * M * P = Matrix.diagonal d

end

end awesome_exams.ma103.final.y2024_spring.p5
