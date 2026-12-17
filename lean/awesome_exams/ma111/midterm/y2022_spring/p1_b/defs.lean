module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_b

@[expose] public section

/-- 域 `K` 上的 `3 × 3` 矩阵 `N` 是幂零矩阵：存在正整数 `k : ℕ`
（即 `0 < k`）使得 `N ^ k = 0`，其中 `N ^ k` 为矩阵乘法下的 `k` 次幂。
零矩阵取 `k = 1` 即满足幂零条件；`k` 不要求是最小的幂零指数。 -/
def IsNilpotentMatrix {K : Type*} [Field K] (N : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

/-- 域 `K` 上的两个 `n × n` 矩阵 `A`、`B` 相似：存在可逆矩阵 `P`
（即 `P.det ≠ 0`）使得 `A * P = P * B`。由于 `P` 可逆，该条件等价于
`P⁻¹ * A * P = B`，即相似变换把 `A` 变为 `B`（方向为 `P⁻¹ A P = B`，
而非 `P A P⁻¹ = B`）。 -/
def AreSimilar {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, P.det ≠ 0 ∧ A * P = P * B

end

end awesome_exams.ma111.midterm.y2022_spring.p1_b
