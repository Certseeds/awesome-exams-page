module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p5

@[expose] public section

/-!
# MA103 2024 秋期中 第五大题：定义

子空间 `V = {x : ℝ³ | x₁ + x₂ + x₃ = 0}`、基向量 `v1, v2`、线性映射 `T` 及其矩阵表示。
-/

/-- 坐标求和线性泛函 `x ↦ x₀ + x₁ + x₂`。 -/
def sumLin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, RingHom.id_apply]; ring

/-- 子空间 `V = {x : ℝ³ | x₁ + x₂ + x₃ = 0}`。 -/
def V : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker sumLin

/-- 向量 `v₁ = (-1, 1, 0)`。 -/
def v1 : Fin 3 → ℝ := ![-1, 1, 0]

/-- 向量 `v₂ = (-1, 0, 1)`。 -/
def v2 : Fin 3 → ℝ := ![-1, 0, 1]

/-- 线性映射 `T(x) = (2x₁ - x₂, x₂ + x₃, x₁)`（定义在 `ℝ³` 上，限制到 `V` 即题给映射）。 -/
def Tmap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![2 * v 0 - v 1, v 1 + v 2, v 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- `T` 在有序基 `(v₁, v₂)` 与标准基下的表示矩阵（3 行 2 列）。 -/
def matA5 : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-3, -2; 1, 1; -1, -1]

end

end awesome_exams.ma103.midterm.y2024_fall.p5
