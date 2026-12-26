module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_1

@[expose] public section

/-!
# 2022 秋 线性代数 期中 选择题 1-(1)

题面：哪个条件能保证齐次线性方程组（`m` 个方程、`n` 个未知数，
系数矩阵 `A : Matrix (Fin m) (Fin n) ℝ`）有非零解？

正确选项为 (D)：系数矩阵的秩小于 `n`（`Matrix.rank A < n`）。
由秩-零化度定理，`A` 的零空间维数为 `n - rank A > 0`，故存在非零向量 `x` 使 `A *ᵥ x = 0`。
当 `n = 0` 时 `rank A = 0`，前提 `rank A < 0` 不成立，命题自动为真。

其余选项不保证有非零解（理由记录如下，不写入命题）：
- (A) `m ≤ n` 与 (B) `m = n`：例如 `m = n = 1` 取 `A = !![1]`，秩为 `1 = n`，只有零解。
- (C) `m > n`：例如取 `A` 的前 `n` 行拼成单位阵、其余行为零，秩为 `n`，同样只有零解。
-/

/-- 1-(1) 题（正确选项 D）：若系数矩阵 `A` 的秩小于未知数个数 `n`，
则齐次方程组 `A *ᵥ x = 0` 存在非零解。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    Matrix.rank A < n →
      ∃ x : Fin n → ℝ, x ≠ 0 ∧ Matrix.mulVec A x = 0

end

end awesome_exams.ma103.midterm.y2022_fall.p1_1
