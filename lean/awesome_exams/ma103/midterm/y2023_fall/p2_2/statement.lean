module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p2_2

open scoped Matrix

@[expose] public section

/-!
# MA103 2023 秋期中 填空题 2-2

设 `A, B` 为可逆 `n × n` 实矩阵，分块上三角矩阵 `[[A, C], [0, B]]` 的逆写成
`[[A⁻¹, D], [0, B⁻¹]]`，求 `D`。
-/

/-- 2-2 题：分块上三角矩阵的逆的右上块 `D = -A⁻¹ * C * B⁻¹`。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℝ),
    A⁻¹ * A = 1 → B⁻¹ * B = 1 →
    Matrix.fromBlocks A C (0 : Matrix (Fin n) (Fin n) ℝ) B *
      Matrix.fromBlocks A⁻¹ D (0 : Matrix (Fin n) (Fin n) ℝ) B⁻¹ = 1 →
      D = -A⁻¹ * C * B⁻¹

end

end awesome_exams.ma103.midterm.y2023_fall.p2_2
