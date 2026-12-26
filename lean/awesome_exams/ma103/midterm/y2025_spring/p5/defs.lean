module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2025 春期中 第五大题：定义

对称化映射 `T(A) = A + Aᵀ`、核子空间 `kerT`、反对称基矩阵 `matK`、
有序基 `(E11, E12, E21, E22)` 与 `T` 在该基下的矩阵表示 `Mrep`。
-/

/-- 对称化映射 `Tmat A = A + A.transpose`。 -/
def Tmat (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A + A.transpose

/-- `Tmat` 的线性映射版本。 -/
def Tlin : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := Tmat
  map_add' X Y := by
    simp [Tmat, Matrix.transpose_add, add_add_add_comm]
  map_smul' c X := by
    simp [Tmat, Matrix.transpose_smul]

/-- `T` 的核子空间 `{A | Tmat A = 0}`。 -/
def kerT : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LinearMap.ker Tlin

/-- 反对称基矩阵 `K = !![0, 1; -1, 0]`。 -/
def matK : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- (D) 方程 `T(A) = [[1,2],[2,1]]` 的一个对称特解。 -/
noncomputable def matA0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1; 1, 1 / 2]

/-- 有序基的第一个矩阵 `E11`。 -/
def v1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- 有序基的第二个矩阵 `E12`。 -/
def v2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- 有序基的第三个矩阵 `E21`。 -/
def v3 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- 有序基的第四个矩阵 `E22`。 -/
def v4 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- 有序基 `(E11, E12, E21, E22)`。 -/
def basisV : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![v1, v2, v3, v4]

/-- `T` 在有序基 `(E11, E12, E21, E22)` 下的矩阵表示。 -/
def Mrep : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 2]

end

end awesome_exams.ma103.midterm.y2025_spring.p5
