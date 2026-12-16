module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p2

open scoped Matrix

@[expose] public section

/-- 矩阵 `A : Matrix (Fin 3) (Fin 5) ℝ` 的行空间：由 `A` 的三行向量张成的 `ℝ⁵` 的子空间。 -/
def rowSpace (A : Matrix (Fin 3) (Fin 5) ℝ) : Submodule ℝ (Fin 5 → ℝ) :=
  Submodule.span ℝ (Set.range A.row)

/-- 矩阵 `A` 的列空间：线性映射 `X ↦ A X` 的像，即 `ℝ³` 的子空间。 -/
def colSpace (A : Matrix (Fin 3) (Fin 5) ℝ) : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.range A.mulVecLin

/-- 第 2-3 题中的映射 `T` 作为函数：把行空间中的向量 `X` 送到 `A X ∈ C(A)`。 -/
def Tfun (A : Matrix (Fin 3) (Fin 5) ℝ) (x : rowSpace A) : colSpace A :=
  ⟨A *ᵥ x.1, ⟨x.1, rfl⟩⟩

end

end awesome_exams.ma107.final.y2020_fall.p2
