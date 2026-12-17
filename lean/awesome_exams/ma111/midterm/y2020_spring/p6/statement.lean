module

public import awesome_exams.ma111.midterm.y2020_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p6

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 6 题：命题

题面：设 $J = J_{n}(1)$ 为特征值是 $1$ 的 $n$ 阶 Jordan 块，其中 $n \geq 2$。
三个小问分别对应 `p6_1_stmt`、`p6_2_stmt`、`p6_3_stmt`，量词顺序统一为
`n : ℕ`（`2 ≤ n`）→ `k : ℕ`（`0 < k`，对应 $k \in \mathbb{N}^{*}$）。
-/

/-- 第 6 题 (6-1)：对每个 `n ≥ 2` 与每个正整数 `k`，`J ^ k` 的第 `i` 行第 `j` 列元素为
`binom(k, j - i)`（当 `i ≤ j`）与 `0`（当 `i > j`）。即
`J ^ k = ∑_{r=0}^{n-1} binom(k, r) N ^ r`（`J = I + N`，`N` 为严格上三角移位矩阵）。 -/
abbrev p6_1_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 0 < k →
    (jordanBlock n 1) ^ k =
      fun i j : Fin n =>
        if (i : ℕ) ≤ (j : ℕ) then (Nat.choose k ((j : ℕ) - (i : ℕ)) : ℂ) else 0

/-- 第 6 题 (6-2)：对每个 `n ≥ 2` 与每个正整数 `k`，`J ^ k` 与 `J = J_n(1)` 相似
（`AreSimilar (J ^ k) J`：存在可逆矩阵 `P` 使 `(J ^ k) * P = P * J`）。 -/
abbrev p6_2_stmt : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (k : ℕ), 0 < k →
    AreSimilar ((jordanBlock n 1) ^ k) (jordanBlock n 1)

/-- 第 6 题 (6-3)：当 `n = 3` 时，反序置换矩阵 `P = revPerm3` 可逆（`revPerm3.det ≠ 0`）
且满足 `J * P = P * Jᵀ`（即 `J * revPerm3 = revPerm3 * Matrix.transpose J`）。
因 `revPerm3` 可逆且 `revPerm3 = revPerm3⁻¹`，这等价于题面的 `P⁻¹ * J * P = Jᵀ`。 -/
abbrev p6_3_stmt : Prop :=
  revPerm3.det ≠ 0 ∧
    jordanBlock 3 1 * revPerm3 = revPerm3 * Matrix.transpose (jordanBlock 3 1)

end

end awesome_exams.ma111.midterm.y2020_spring.p6
