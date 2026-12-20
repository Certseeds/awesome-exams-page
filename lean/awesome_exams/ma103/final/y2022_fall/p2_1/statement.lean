module

public import awesome_exams.ma103.final.y2022_fall.p2_1.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_1

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-1

设 `2 × 2` 复矩阵 `A` 有两个线性无关的特征向量 `v₁, v₂`，且
`A² (v₁ - v₂) = 2 v₁ + v₂`，则 `det(A⁴) = 4`。

（若要求矩阵为实矩阵，则前提在 `ℝ` 上不可满足；故按复数域 `ℂ` 形式化，
详见 `defs.lean` 的数域说明。）
-/

/-- 2-1 题：对任意复 `2 × 2` 矩阵 `A` 与线性无关特征向量 `v₁, v₂`，
若 `A² *ᵥ (v₁ - v₂) = 2 • v₁ + v₂`，则 `det (A^4) = 4`。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (v1 v2 : Fin 2 → ℂ),
    LinearIndependent ℂ ![v1, v2] →
    IsEigenvector A v1 →
    IsEigenvector A v2 →
    (A ^ 2) *ᵥ (v1 - v2) = (2 : ℂ) • v1 + v2 →
    Matrix.det (A ^ 4) = (4 : ℂ)

end

end awesome_exams.ma103.final.y2022_fall.p2_1
