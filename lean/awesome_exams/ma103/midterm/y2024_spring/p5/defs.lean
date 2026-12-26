module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 第五大题：定义

给定 `A = matA5 = !![1, 1; 0, 2]`，线性映射 `T : M₂(ℝ) → M₂(ℝ)` 定义为
`T(X) = X * A + A * X`。有序基为 `(E₁₁, E₁₂, E₂₁, E₂₂)`，
`Mrep` 为 `T` 在该有序基下的表示矩阵，`C0` 为方程 `T(C) = !![1, 2; 3, 4]` 的唯一解。
-/

/-- 题给矩阵 `A = !![1, 1; 0, 2]`。 -/
def matA5 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]

/-- 映射 `T(X) = X * A + A * X`（普通函数形式，便于展开计算）。 -/
def Tmat (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  X * matA5 + matA5 * X

/-- 基向量 `v₁ = E₁₁`。 -/
def v1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- 基向量 `v₂ = E₁₂`。 -/
def v2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- 基向量 `v₃ = E₂₁`。 -/
def v3 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- 基向量 `v₄ = E₂₂`。 -/
def v4 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- 有序基向量族 `(v₁, v₂, v₃, v₄) = (E₁₁, E₁₂, E₂₁, E₂₂)`。 -/
def vs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![v1, v2, v3, v4]

/-- `T` 在有序基 `(v₁, v₂, v₃, v₄)` 下的表示矩阵（第 `j` 列为 `T(v_j)` 的坐标）。 -/
def Mrep : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 1, 0; 1, 3, 0, 1; 0, 0, 3, 0; 0, 0, 1, 4]

/-- 方程 `T(C) = !![1, 2; 3, 4]` 的唯一解 `C₀ = !![0, 5/12; 1, 3/4]`。 -/
noncomputable def C0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 5 / 12; 1, 3 / 4]

end

end awesome_exams.ma103.midterm.y2024_spring.p5
