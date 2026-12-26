module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2025_spring.p4

open scoped Matrix

@[expose] public section

/-!
# MA103 2025 春期中 第四大题：定义

含参数 `λ, μ` 的线性方程组 `A x = b(λ, μ)` 的系数矩阵、右端向量，
以及相容时的特解与齐次解空间的三个基向量。
-/

/-- 方程组的 `4 × 5` 系数矩阵。 -/
def matA : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, 1, 1, 1, 1; 3, 2, 1, 1, -3; 0, 1, 2, 2, 6; 5, 4, 3, 3, -1]

/-- 右端向量 `(1, λ, 3, μ)ᵀ`。 -/
def vecB (lam mu : ℝ) : Fin 4 → ℝ :=
  ![1, lam, 3, mu]

/-- 当 `λ = 0, μ = 2` 时方程组的一个特解 `(-2, 3, 0, 0, 0)ᵀ`。 -/
def vecXp : Fin 5 → ℝ :=
  ![-2, 3, 0, 0, 0]

/-- 齐次解空间基向量 `v₁ = (1, -2, 1, 0, 0)ᵀ`。 -/
def vN1 : Fin 5 → ℝ :=
  ![1, -2, 1, 0, 0]

/-- 齐次解空间基向量 `v₂ = (1, -2, 0, 1, 0)ᵀ`。 -/
def vN2 : Fin 5 → ℝ :=
  ![1, -2, 0, 1, 0]

/-- 齐次解空间基向量 `v₃ = (5, -6, 0, 0, 1)ᵀ`。 -/
def vN3 : Fin 5 → ℝ :=
  ![5, -6, 0, 0, 1]

end

end awesome_exams.ma103.midterm.y2025_spring.p4
