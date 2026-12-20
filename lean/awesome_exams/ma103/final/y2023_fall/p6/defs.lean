module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p6

open scoped Matrix

@[expose] public section

/-- 实方阵 $B$ 对应的二次型 $y^{\top} B y = \sum_i y_i (B y)_i$。 -/
def quadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, y i * (Matrix.mulVec B y) i

/-- 实对称矩阵 $B$ 对应的二次型负定：对任意非零实向量 $y$，有 $y^{\top} B y < 0$。 -/
def IsNegativeDefinite {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.IsSymm B ∧ ∀ y : Fin n → ℝ, y ≠ 0 → quadForm B y < 0

/-- 第 6 题中的含参二次型
$f(x_1,x_2,x_3) = (\lambda-3)x_1^2 + 4x_1x_2 + \lambda x_2^2 + (\lambda-1)x_3^2$。 -/
def f6 (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (lam - 3) * (x 0) ^ 2 + 4 * x 0 * x 1 + lam * (x 1) ^ 2 + (lam - 1) * (x 2) ^ 2

/-- 第 6-a 题给出的实对称矩阵
$A_\lambda = \begin{bmatrix}\lambda-3 & 2 & 0\\ 2 & \lambda & 0\\
0 & 0 & \lambda-1\end{bmatrix}$。 -/
def matA6 (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam - 3, 2, 0; 2, lam, 0; 0, 0, lam - 1]

end

end awesome_exams.ma103.final.y2023_fall.p6
