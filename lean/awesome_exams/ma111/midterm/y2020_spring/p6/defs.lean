module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p6

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 6 题：定义

题面：设 $J = J_{n}(1)$ 为特征值是 $1$ 的 $n$ 阶 Jordan 块，其中 $n \geq 2$。

- 6-1：对每个 $k \in \mathbb{N}^{*}$，计算 $J^{k}$。
- 6-2：证明：对于每个 $k \in \mathbb{N}^{*}$，$J^{k}$ 都与 $J$ 相似。
- 6-3：假设 $n = 3$。写出一个可逆矩阵 $P$ 使得 $P^{-1} J P = J^{T}$。

矩阵元素按标准行/列约定 `(M)_{i,j} = M i j`（`i` 为行指标、`j` 为列指标）。
`jordanBlock n 1` 即主对角线全为 `1`、严格上对角线 `(i, i+1)` 全为 `1`、其余为 `0` 的
矩阵，故 `jordanBlock n 1 = I + N`，其中 `N` 是严格上三角移位矩阵（`N_{i,i+1} = 1`，
`N ^ n = 0`）。于是 `(J ^ k)_{i,j} = binom(k, j - i)`（`i ≤ j`）与 `0`（`i > j`）。
-/

/-- `n` 阶 Jordan 块 `J_n(a)`：主对角线 `(i, i)` 全为 `a`，上对角线 `(i, i + 1)` 全为 `1`
（即 `j = i + 1`），其余位置为 `0`。 -/
def jordanBlock (n : ℕ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then a else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- 特征值为 `1` 的 `n` 阶 Jordan 块 `J = J_n(1) = jordanBlock n 1 = I + N`。 -/
abbrev J (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := jordanBlock n 1

/-- 矩阵相似：`AreSimilar A B` 表示存在可逆矩阵 `P`（`P.det ≠ 0`）使得 `A * P = P * B`。
在 `P.det ≠ 0` 下这与 `P⁻¹ * A * P = B` 等价（`A * P = P * B` 两边左乘 `P⁻¹` 得
`P⁻¹ * A * P = B`；反向则两边右乘 `P`）。 -/
def AreSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ A * P = P * B

/-- 6-3 中取的反序置换矩阵（`3 × 3`）：把基向量 `e₁, e₂, e₃` 反序为 `e₃, e₂, e₁`，
满足 `P = P⁻¹ = Pᵀ`。 -/
def revPerm3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

end

end awesome_exams.ma111.midterm.y2020_spring.p6
