module

public import awesome_exams.ma103.midterm.y2020_unknown.p6.defs -- shake: keep

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2020_unknown.p6

open scoped Matrix

@[expose] public section

/-!
# MA103 2020 期中 第六大题（对称矩阵乘积的对称性）

设 `A, B` 为 `n × n` 对称矩阵，问 `A * B` 是否必然对称？
答案是否定的。一般地 `(A * B)ᵀ = Bᵀ * Aᵀ = B * A`，故 `(A * B)ᵀ = A * B`
等价于 `A * B = B * A`（即可交换），对称矩阵未必可交换。

具体反例（`n = 2`）：取 `matA = !![0, 1; 1, 0]`、`matB = !![1, 0; 0, 2]`，
二者均对称，而 `matA * matB = !![0, 2; 1, 0]` 的转置为 `!![0, 1; 2, 0]`，与原乘积不等。
-/

/-- 第六大题命题：存在对称实矩阵 `A, B` 使其乘积 `A * B` 不对称（即转置不等于自身）。 -/
abbrev p6_stmt : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
    Aᵀ = A ∧ Bᵀ = B ∧ (A * B)ᵀ ≠ A * B

end

end awesome_exams.ma103.midterm.y2020_unknown.p6
