module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2024_fall.p1_1

@[expose] public section

/-!
# MA103 2024 秋期中 选择题 1-1

题面：设 `A` 为 `m × n` 实矩阵，`m < n`，且对任意 `b ∈ R^m`，方程 `A x = b`
都有解。下列哪项断言必然成立？
- (A) 对每个 `b ∈ R^m`，`A x = b` 有唯一解；
- (B) 对任意 `d ∈ R^n`，`Aᵀ x = d` 有解；
- (C) `N(A) = {0}`；
- (D) `A` 存在右逆矩阵。

正确选项为 (D)：`A.mulVec` 为满射等价于 `A` 有右逆矩阵 `R`，使 `A * R = 1`。

其余选项不成立的原因（记录在注释中，不写入命题）：
- (A) `m < n` 列数多于行数，齐次方程组必有非零解，解不可能唯一；
- (B) `Aᵀ` 为 `n × m` 矩阵，满列秩只有 `m < n` 秩，`Aᵀ x = d` 不可能对任意 `d` 有解
  （若有解则推出 `N(A) = {0}`，与 `m < n` 矛盾）；
- (C) 由 `m < n`，`N(A)` 维数至少为 `n - m > 0`，故 `N(A)` 非平凡，不等于 `{0}`。
-/

/-- 1-1 题（正确选项 D）：`A` 对任意右端项可解当且仅当蕴含存在右逆，此处断言右逆存在。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (m n : ℕ), m < n → ∀ A : Matrix (Fin m) (Fin n) ℝ,
    (∀ b : Fin m → ℝ, ∃ x : Fin n → ℝ, A.mulVec x = b) →
    ∃ R : Matrix (Fin n) (Fin m) ℝ, A * R = 1

end

end awesome_exams.ma103.midterm.y2024_fall.p1_1
