module

public import awesome_exams.ma103.midterm.y2023_fall.p4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2023_fall.p4

@[expose] public section

/-!
# MA103 2023 秋期中 第四大题

题面：讨论参数 `a` 取何值时，矩阵方程 `A X = B` 无解、有唯一解或有无穷多解，并求解。
其中 `A = !![1, -1, -1; 2, a, 1; -1, 1, a]`，
`B = !![2, 2; 1, a; -a - 1, -2]`，`X` 为 `3×2` 矩阵。

结论（已用行阶梯形与显式验证核对）：
- 无解当且仅当 `a = -2`（`p4_1_stmt`）；
- 唯一解当且仅当 `a ≠ 1` 且 `a ≠ -2`，唯一解为 `Xunique a`（`p4_2_stmt`）；
- 无穷多解当且仅当 `a = 1`（由 `p4_1_stmt` 与 `p4_2_stmt` 亦知），此时通解由两个
  独立自由参数 `k₁, k₂` 给出（`p4_3_stmt` 给出解集与该参数化形式的精确等价，
  因参数任意故解集无限）。
-/

/-- 方程 `A(a) X = B(a)` 有解当且仅当 `a ≠ -2`（即无解当且仅当 `a = -2`）。 -/
abbrev p4_1_stmt : Prop :=
  ∀ a : ℝ, (∃ X : Matrix (Fin 3) (Fin 2) ℝ, matA a * X = matB a) ↔ a ≠ -2

/-- 当 `a ≠ 1` 且 `a ≠ -2` 时，`Xunique a` 是方程的解且为唯一解。 -/
abbrev p4_2_stmt : Prop :=
  ∀ a : ℝ, a ≠ 1 → a ≠ -2 →
    matA a * Xunique a = matB a ∧
      ∀ X : Matrix (Fin 3) (Fin 2) ℝ, matA a * X = matB a → X = Xunique a

/-- 当 `a = 1` 时，`X` 是解当且仅当 `X` 可写成含独立参数 `k₁, k₂` 的通解形式。 -/
abbrev p4_3_stmt : Prop :=
  ∀ X : Matrix (Fin 3) (Fin 2) ℝ,
    matA 1 * X = matB 1 ↔
      ∃ k₁ k₂ : ℝ, X = !![1, 1; -k₁ - 1, -k₂ - 1; k₁, k₂]

end

end awesome_exams.ma103.midterm.y2023_fall.p4
