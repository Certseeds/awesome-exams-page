module

public import awesome_exams.ma103.final.y2022_fall.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p1_1

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 选择题 1-1

设 `A, B, C` 为 `n × n` 实矩阵，`B` 可逆且 `A B = C`。命题断言正确选项 (C)：
`A` 与 `C` 的列空间相同。

其余选项不必然成立（仅记录理由，不在命题中重复）：
- (A) 行空间不一定相同：取 `n = 2`，
  `A = [[1, 0], [0, 0]]`，`B = [[0, 1], [1, 0]]`（可逆），
  `C = A B = [[0, 1], [0, 0]]`，则 `rowSpace A = span{(1,0)}`
  而 `rowSpace C = span{(0,1)}`。
- (B) 零空间不一定相同：同上例，`nullSpace A = span{(0,1)}`
  而 `nullSpace C = span{(1,0)}`。
- (D) 行列式不一定相同：取 `n = 2`，`A = I`，`B = 2 I`，`C = 2 I`，
  则 `det A = 1`，`det C = 4`。
- (C) 必然成立：`C = A B` 且 `B` 可逆，`C` 的每一列是 `A` 的列的线性组合；
  反过来 `A = C B⁻¹`，故 `A` 的列也是 `C` 的列的线性组合，于是列空间相等。
-/

/-- 1-1 题（正确选项 C 并排除错项 A、B、D）：对任意阶数 `n`、任意 `n × n` 实矩阵 `A, B, C`，
若 `B` 可逆且 `A B = C`，则 `A` 与 `C` 的列空间相同；而 (A) 行空间、(B) 零空间、(D) 行列式
均不必然相同。 -/
abbrev p1_1_stmt : Prop :=
  (∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    IsInvertibleMat B → A * B = C → columnSpace A = columnSpace C) ∧
  ¬ (∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    IsInvertibleMat B → A * B = C → rowSpace A = rowSpace C) ∧
  ¬ (∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    IsInvertibleMat B → A * B = C → nullSpace A = nullSpace C) ∧
  ¬ (∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    IsInvertibleMat B → A * B = C → A.det = C.det)

end

end awesome_exams.ma103.final.y2022_fall.p1_1
