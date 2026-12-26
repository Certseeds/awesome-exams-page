module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p4

open scoped Matrix

@[expose] public section

/-!
# 第四大题（线性变换的基、表示矩阵与可逆性）公共定义

`α₁ = (1, 0, 1)ᵀ, α₂ = (2, 1, 3)ᵀ, α₃ = (0, 2, 1)ᵀ`，
`T(α₁) = (1, 0, 0)ᵀ, T(α₂) = (1, 1, 2)ᵀ, T(α₃) = (0, 1, 1)ᵀ`。
以 `α₁, α₂, α₃` 为列的矩阵 `alphaMat` 的行列式为 `-1 ≠ 0`，
故构成 `ℝ³` 的一组基。
`T` 在标准基下的表示矩阵为 `repMat = V * Alpha⁻¹`（`V = valMat`），
其行列式为 `1 ≠ 0`。
-/

/-- 向量 `α₁ = (1, 0, 1)ᵀ`。 -/
def vecα1 : Fin 3 → ℝ := ![1, 0, 1]

/-- 向量 `α₂ = (2, 1, 3)ᵀ`。 -/
def vecα2 : Fin 3 → ℝ := ![2, 1, 3]

/-- 向量 `α₃ = (0, 2, 1)ᵀ`。 -/
def vecα3 : Fin 3 → ℝ := ![0, 2, 1]

/-- 以 `α₁, α₂, α₃` 为列构成的矩阵 `Alpha`。 -/
def alphaMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 2, 0; 0, 1, 2; 1, 3, 1]

/-- 像向量 `T(α₁) = (1, 0, 0)ᵀ`。 -/
def valα1 : Fin 3 → ℝ := ![1, 0, 0]

/-- 像向量 `T(α₂) = (1, 1, 2)ᵀ`。 -/
def valα2 : Fin 3 → ℝ := ![1, 1, 2]

/-- 像向量 `T(α₃) = (0, 1, 1)ᵀ`。 -/
def valα3 : Fin 3 → ℝ := ![0, 1, 1]

/-- 以 `T α₁, T α₂, T α₃` 为列构成的矩阵 `V`。 -/
def valMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 1; 0, 2, 1]

/-- `T` 在标准基下的表示矩阵 `A = V * Alpha⁻¹`。 -/
def repMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 1, -2; -1, 0, 1; -3, -1, 3]

end

end awesome_exams.ma103.midterm.y2022_fall.p4
