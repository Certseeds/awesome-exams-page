module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.ContinuousFunctionalCalculus

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_spring.p1_5

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春期中 选择题 1-5

题面：设 `A, B` 为两个 `n × n` 矩阵，下列哪项断言是错误的？
- (A) 若 `A, B` 均为对称矩阵，则 `A * B` 为对称矩阵；
- (B) 若 `A, B` 均可逆，则 `A * B` 可逆；
- (C) 若 `A, B` 均为置换矩阵，则 `A * B` 为置换矩阵；
- (D) 若 `A, B` 均为上三角矩阵，则 `A * B` 为上三角矩阵。

正确选项为 (A)，即 (A) 为错误断言。
一般有 `(A * B)ᵀ = B * A`，不必等于 `A * B`。
具体反例（`n = 2`）：取 `A = !![0, 1; 1, 0]`、`B = !![1, 0; 0, 2]`，二者均对称，
但 `A * B = !![0, 2; 1, 0]` 不对称，故 (A) 在 `2 × 2` 实对称矩阵上已为假。
（其余选项 (B)(C)(D) 在一般 `n` 下均为真：可逆矩阵乘积可逆；置换对应置换复合；
上三角矩阵之积仍为上三角矩阵。）
-/

/-- 1-5 题（选错误项 A）：对称矩阵之积未必对称（`2 × 2` 实矩阵反例）。 -/
abbrev p1_5_stmt : Prop :=
  ¬ (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → Bᵀ = B → (A * B)ᵀ = A * B)

end

end awesome_exams.ma103.midterm.y2024_spring.p1_5
