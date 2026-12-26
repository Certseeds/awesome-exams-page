module

public import awesome_exams.ma103.midterm.y2020_unknown.p1_3.defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p1_3

open scoped Matrix

@[expose] public section

/-!
# 2020 线性代数 期中 选择题 1-(3)

题面：设 `A` 为 `3 × 3` 矩阵，`B` 为把 `A` 的第二列加到第一列得到的矩阵；
若交换 `B` 的第二、三行后得到单位矩阵 `I`，给定
`P₁ = [[1,0,0],[1,1,0],[0,0,1]]`，`P₂ = [[1,0,0],[0,0,1],[0,1,0]]`，求 `A`。

正确选项为 (D)：`A = P₂ * P₁⁻¹`。
其中 `P₁⁻¹ = !![1,0,0; -1,1,0; 0,0,1]`，化简得 `A = !![1,0,0; 0,0,1; -1,1,0]`。
由 `P₂ * (A * P₁) = 1` 左乘 `P₂⁻¹`（注意 `P₂⁻¹ = P₂`）再右乘 `P₁⁻¹` 即得 `A = P₂ * P₁⁻¹`。

其余选项代入 `P₂ * (A * P₁) = 1` 均不成立（因为 `P₂ * P₁ ≠ 1` 且
`P₂ * (P₁ * P₂) * P₁ ≠ 1` 等可直接矩阵乘法核对）。
-/

/-- 1-(3) 题（正确选项 D）：若交换 `A * P₁`（第 2 列加到第 1 列）的第 2、3 行后
得到单位矩阵，即 `P₂ * (A * P₁) = 1`，则 `A = P₂ * P₁⁻¹`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, P2 * (A * P1) = 1 → A = P2 * P1⁻¹

end

end awesome_exams.ma103.midterm.y2020_unknown.p1_3
