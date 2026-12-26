module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p5

@[expose] public section

/-!
# MA103 2023 秋期中 第五大题：定义

矩阵空间 `M₂(ℝ)` 到 `ℝ³` 的线性映射 `T(X)` 由三个矩阵 `A, B, C` 的
`trace (Mᵀ * X)` 给出。定义线性映射 `Tmap`、向量值函数 `Tvec`、
`M₂(ℝ)` 的有序基 `(v₁, v₂, v₃, v₄)`、表示矩阵 `Mrep` 与方程特解 `X0`。
-/

/-- 矩阵 `A = !![1, 0; 0, -1]`。 -/
def matA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- 矩阵 `B = !![0, 1; 0, 0]`。 -/
def matB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- 矩阵 `C = !![0, 0; 1, 0]`。 -/
def matC : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- 向量值函数 `T(X) = (tr(AᵀX), tr(BᵀX), tr(CᵀX))`。 -/
def Tvec (X : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![Matrix.trace (matA.transpose * X), Matrix.trace (matB.transpose * X),
    Matrix.trace (matC.transpose * X)]

/-- 线性映射 `T : M₂(ℝ) →ₗ[ℝ] ℝ³`。 -/
def Tmap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := Tvec
  map_add' X Y := by
    ext i
    fin_cases i <;>
      simp [Tvec, Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext i
    fin_cases i <;>
      simp [Tvec, Matrix.trace_smul]

/-- 有序基向量 `v₁`。 -/
def v1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- 有序基向量 `v₂`。 -/
def v2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- 有序基向量 `v₃`。 -/
def v3 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- 有序基向量 `v₄`。 -/
def v4 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `M₂(ℝ)` 的有序基向量族 `(v₁, v₂, v₃, v₄)`。 -/
def vs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![v1, v2, v3, v4]

/-- `T` 在基 `(v₁, v₂, v₃, v₄)` 与标准基下的表示矩阵 `M`（3 行 4 列）。 -/
def Mrep : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

/-- 方程 `T(X) = (1, -2, 1)` 的一组具体解 `X₀`。 -/
noncomputable def X0 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -2; 1, -1 / 2]

end

end awesome_exams.ma103.midterm.y2023_fall.p5
