module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 第六大题

题面：设 `A, B` 为 `n` 阶实矩阵，满足 `A² = A`、`B² = B` 且 `(A + B)² = A + B`
（即 `A, B, A + B` 均为幂等矩阵），证明 `A * B = 0`。
-/

/-- 第六大题：若 `A, B, A + B` 均为幂等实方阵，则 `A * B = 0`。
（纯非交换环代数结论：`AB + BA = 0` 推出 `ABA = -AB = -BA`，进而 `AB = BA = 0`。） -/
abbrev p6_stmt : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A ^ 2 = A → B ^ 2 = B → (A + B) ^ 2 = A + B → A * B = 0

end

end awesome_exams.ma103.midterm.y2024_spring.p6
