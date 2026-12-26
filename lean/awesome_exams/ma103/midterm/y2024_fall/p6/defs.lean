module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p6

@[expose] public section

/-!
# MA103 2024 秋期中 第六大题：定义

交换子空间 `U = {B ∈ M₃(ℝ) | A * B = B * A}` 及其一组基 `B1, B2, B3`。
-/

/-- 题给矩阵 `A = !![1, 1, 1; 0, 0, 1; 0, 0, -1]`。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 0, 0, 1; 0, 0, -1]

/-- 交换子线性映射 `B ↦ A * B - B * A`。 -/
def commLin : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun B := matA * B - B * matA
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    module
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
    module

/-- 与 `matA` 可交换的矩阵构成的子空间 `U`。 -/
def U : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LinearMap.ker commLin

/-- 基矩阵 `B₁`。 -/
def B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 0, 0, 0; 0, 0, 0]

/-- 基矩阵 `B₂`（单位矩阵）。 -/
def B2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- 基矩阵 `B₃`。 -/
def B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 1; 0, 0, -1]

end

end awesome_exams.ma103.midterm.y2024_fall.p6
