module

public import awesome_exams.ma103.final.y2022_fall.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2022_fall.p3

open scoped Matrix

@[expose] public section

/-!
# 2022 秋 线性代数 期末 第三题

设 `A_n` 为 `n × n` 三对角矩阵（主对角线 `1`，相邻副对角线 `-a`），
`D_n = det(A_n)`。按第一行展开得 `D_n = D_{n-1} - a² D_{n-2}`（`n ≥ 3`），
初始值 `D_1 = 1, D_2 = 1 - a²`。

- (A) 递推常数为 `b = 1, c = -a²`；当 `a ≠ 0` 时由 `n = 3, 4` 的方程唯一确定；
  当 `a = 0` 时 `D_n = 1`，任意满足 `b + c = 1` 的常数均成立。
- (B) 状态向量 `x_n = (D_n, D_{n-1})ᵀ` 满足 `x_n = B x_{n-1}`，可取
  `B = [[1, -a²], [1, 0]]`。
- (C) 当 `a² = 3/16` 时，递推特征根为 `3/4` 和 `1/4`，得
  `D_n = (3^{n+1} - 1) / 2^{2n+1}`。
-/

/-- 3(A) 题：递推常数 `(b, c)` 的完整解集为
`{(b, c) : a = 0 ∧ b + c = 1} ∪ {a ≠ 0 ∧ b = 1 ∧ c = -a²}`，
即 `b = 1, c = -a²`，并在退化情形 `a = 0` 时附加所有 `b + c = 1`。 -/
abbrev p3_a_stmt : Prop :=
  ∀ a b c : ℝ,
    IsRecurrenceConstants a b c ↔
      (a = 0 ∧ b + c = 1) ∨ (a ≠ 0 ∧ b = 1 ∧ c = -a ^ 2)

/-- 3(B) 题：矩阵 `B = [[1, -a²], [1, 0]]` 满足 `x_n = B x_{n-1}`（`n ≥ 3`）。 -/
abbrev p3_b_stmt : Prop :=
  ∀ a : ℝ, IsTransitionMatrix a (transitionMat a)

/-- 3(C) 题：当 `a² = 3/16` 时，对一切 `n ≥ 3`，
`det(A_n) = (3^{n+1} - 1) / 2^{2n+1}`。 -/
abbrev p3_c_stmt : Prop :=
  ∀ (a : ℝ) (n : ℕ),
    a ^ 2 = 3 / 16 →
    3 ≤ n →
    detAn n a = ((3 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ (2 * n + 1)

/-- 第三题整体命题：(A)、(B)、(C) 三小问的合取。 -/
abbrev p3_stmt : Prop :=
  p3_a_stmt ∧ p3_b_stmt ∧ p3_c_stmt

end

end awesome_exams.ma103.final.y2022_fall.p3
