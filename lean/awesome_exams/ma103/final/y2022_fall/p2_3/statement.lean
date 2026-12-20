module

public import awesome_exams.ma103.final.y2022_fall.p2_3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p2_3

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 填空题 2-3

设 `3 × 3` 矩阵 `A` 的特征值为 `-1, 0, 1`，且
`(A + a I₃) A (A - b I₃) = 0`。由于特征值互异，`A` 可对角化；
条件等价于多项式 `(λ + a) λ (λ - b)` 在所有特征值 `λ ∈ {-1, 0, 1}` 处为零。
- `λ = 0` 自动满足；
- `λ = 1` 给出 `(1 + a)(1 - b) = 0`；
- `λ = -1` 给出 `(a - 1)(1 + b) = 0`。

解得完整解集为 `(a, b) = (1, 1)` 或 `(a, b) = (-1, -1)`。
-/

/-- 2-3 题：对任意特征值为 `-1, 0, 1` 的 `3 × 3` 实矩阵 `A` 与实数 `a, b`，
`(A + a I₃) A (A - b I₃) = 0` 当且仅当 `(a, b) ∈ {(1, 1), (-1, -1)}`。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ),
    HasEigenvaluesMinusOneZeroOne A →
      ((A + a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * A *
            (A - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ↔
        (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1))

end

end awesome_exams.ma103.final.y2022_fall.p2_3
