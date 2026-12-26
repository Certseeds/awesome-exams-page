module

public import awesome_exams.ma103.midterm.y2024_spring.p7.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p7

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 第七大题

题面：设 `A` 为 `3×2` 实矩阵，`B` 为 `2×3` 实矩阵，且
`A * B = M = !![8, 0, -4; -3/2, 9, -6; -2, 0, 1]`：

- (A) 计算 `(A * B) ^ 2`；
- (B) 求矩阵 `B * A`。
-/

/-- (A) 计算 `(A * B) ^ 2`：直接展开 `M ^ 2` 得字面矩阵 `!![72, 0, -36; ...]`，
即 `9 • M`。 -/
abbrev p7_1_stmt : Prop :=
  ∀ (matA : Matrix (Fin 3) (Fin 2) ℝ) (matB : Matrix (Fin 2) (Fin 3) ℝ),
    matA * matB = matM →
      (matA * matB) ^ 2 = !![72, 0, -36; -(27 / 2), 81, -54; -18, 0, 9]

/-- (B) 求 `B * A`：结果为 `9 • I₂`。
理由：`rank(A * B) = rank(M) = 2` 推出 `A` 列满秩（存在左逆 `L` 使 `L * A = 1`）、
`B` 行满秩（存在右逆 `R` 使 `B * R = 1`），于是
`B * A = (L * A) * (B * A) * (B * R) = L * (A * B) ^ 2 * R
       = 9 • (L * (A * B) * R) = 9 • I₂`。 -/
abbrev p7_2_stmt : Prop :=
  ∀ (matA : Matrix (Fin 3) (Fin 2) ℝ) (matB : Matrix (Fin 2) (Fin 3) ℝ),
    matA * matB = matM →
      matB * matA = 9 • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- 第七大题总命题：`p7_1_stmt` 与 `p7_2_stmt` 的合取。 -/
abbrev p7_stmt : Prop :=
  p7_1_stmt ∧ p7_2_stmt

end

end awesome_exams.ma103.midterm.y2024_spring.p7
