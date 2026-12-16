module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p2

open scoped Matrix

@[expose] public section

/-- 第 2 题给定的 $3\times 4$ 实矩阵
$A = \begin{bmatrix} 1 & 0 & 2 & 1 \\ -2 & 1 & 1 & 2 \\ -1 & 1 & -1 & 0 \end{bmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 2, 1; -2, 1, 1, 2; -1, 1, -1, 0]

/-- 矩阵 `A` 的零空间 $N(A)$，即齐次方程 $Ax = 0$ 的解空间，
作为 $\mathbb{R}^4$ 的子空间。 -/
def nullSpace (A : Matrix (Fin 3) (Fin 4) ℝ) : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin A)

/-- 矩阵 `A` 的行空间 $R(A)$：将每一行视为 $\mathbb{R}^4$ 中的列向量后，
由三行张成的 $\mathbb{R}^4$ 的子空间。 -/
def rowSpace (A : Matrix (Fin 3) (Fin 4) ℝ) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ (Set.range (fun i : Fin 3 => A i))

/-- 矩阵 `A` 的列空间 $C(A)$：线性映射 $x \mapsto Ax$ 的像。
由 `Matrix.range_mulVecLin`，它等于由 `A` 的列向量张成的子空间。 -/
def colSpace (A : Matrix (Fin 3) (Fin 4) ℝ) : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- 由矩阵 `A` 定义的线性映射 $R(A) \to C(A)$，$v \mapsto Av$
（把 $R(A)$ 中的向量视为列向量）。 -/
def mapRtoC (A : Matrix (Fin 3) (Fin 4) ℝ) : rowSpace A →ₗ[ℝ] colSpace A :=
  ((Matrix.mulVecLin A).domRestrict (rowSpace A)).codRestrict (colSpace A)
    (fun v => ⟨(v : Fin 4 → ℝ), rfl⟩)

end

end awesome_exams.ma107.midterm.y2025_fall.p2
