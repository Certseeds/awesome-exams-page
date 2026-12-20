module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p2

open scoped Matrix

@[expose] public section

/-- 第 2 题给定的线性算子 `T : ℝ³ → ℝ³` 在标准基下的实矩阵，
`T(x₁, x₂, x₃) = (2x₁, x₂ - x₃, x₂ + x₃)`。 -/
def matT2R : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0; 0, 1, -1; 0, 1, 1]

/-- 同一矩阵在扩域 `ℂ` 上的表示（用于求复特征值、Jordan 形与复特征空间）。 -/
def matT2C : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, 0, 0; 0, 1, -1; 0, 1, 1]

/-- 题面给定的实线性算子 `T ∈ ℒ(ℝ³)`。 -/
def T2R : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.mulVecLin matT2R

/-- `T` 复化后的算子 `T ∈ ℒ(ℂ³)`。 -/
def T2C : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  Matrix.mulVecLin matT2C

/-- 特征值 `2` 对应的特征向量 `(1, 0, 0)`。 -/
def eigVec2 : Fin 3 → ℂ := ![1, 0, 0]

/-- 特征值 `1 + i` 对应的特征向量 `(0, 1, -i)`。 -/
def eigVecPlus : Fin 3 → ℂ := ![0, 1, -Complex.I]

/-- 特征值 `1 - i` 对应的特征向量 `(0, 1, i)`。 -/
def eigVecMinus : Fin 3 → ℂ := ![0, 1, Complex.I]

/-- 复 Jordan 形（对角矩阵）：`diag(2, 1 + i, 1 - i)`。 -/
noncomputable def jordanForm2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![2, 1 + Complex.I, 1 - Complex.I]

/-- Jordan 基矩阵，其三列依次为 `(1,0,0)`, `(0,1,-i)`, `(0,1,i)`。 -/
def jordanBasisMatrix2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 1; 0, -Complex.I, Complex.I]

/-- `T` 的（实系数）极小多项式候选：
`t³ - 4t² + 6t - 4 = (t - 2)(t² - 2t + 2)`。 -/
noncomputable def minPoly2 : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 +
    Polynomial.C (6 : ℝ) * Polynomial.X - Polynomial.C (4 : ℝ)

end

end awesome_exams.ma103.final.y2021_fall.p2
