module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_1

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-1：数域选择

题面说 `A` 是 `2 × 2` 矩阵，`v₁, v₂` 是线性无关的特征向量，且
`A² (v₁ - v₂) = 2 v₁ + v₂`，求 `det(A⁴)`。

若在实数域 `ℝ` 上理解，设 `A v₁ = λ₁ v₁`, `A v₂ = λ₂ v₂`，比较线性无关向量的系数得
`λ₁² = 2` 与 `-λ₂² = 1`，即 `λ₂² = -1`，在 `ℝ` 中无解，前提为空。
为使题目有非空实质内容并符合题目答案 `4`，本题在复数域 `ℂ` 上表述。
此时 `λ₁⁴ = 4`，`λ₂⁴ = 1`，`det(A⁴) = (λ₁ λ₂)⁴ = 4`。
-/

/-- 复向量 `v` 是复矩阵 `A` 的特征向量：存在特征值 `lam : ℂ` 使
`v ≠ 0` 且 `A *ᵥ v = lam • v`。 -/
def IsEigenvector (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : Prop :=
  ∃ lam : ℂ, v ≠ 0 ∧ A *ᵥ v = lam • v

end

end awesome_exams.ma103.final.y2022_fall.p2_1
