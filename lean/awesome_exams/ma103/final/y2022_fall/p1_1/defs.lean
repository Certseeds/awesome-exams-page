module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_1

open scoped Matrix

@[expose] public section

/-- 实 `m × n` 矩阵 `A` 的列空间：线性映射 `x ↦ A x` 的像，
作为 `ℝ^m` 的子空间。 -/
def columnSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Fin m → ℝ) :=
  LinearMap.range (Matrix.mulVecLin A)

/-- 实 `m × n` 矩阵 `A` 的行空间：将 `A` 的各行视为 `ℝ^n` 中的向量，
由它们张成的子空间。 -/
def rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (fun i : Fin m => A i))

/-- 实 `m × n` 矩阵 `A` 的零空间：齐次方程 `A x = 0` 的解空间。 -/
def nullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin A)

/-- 方阵可逆（行列式非零）。 -/
def IsInvertibleMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.det ≠ 0

end

end awesome_exams.ma103.final.y2022_fall.p1_1
