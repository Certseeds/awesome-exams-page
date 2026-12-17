module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_a

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-A 题：定义

本题考察 `5` 阶幂零矩阵的 Jordan 标准形：设 `N` 为任意域 `F` 上的 `5` 阶幂零矩阵，
且 `rank N = 3`、`rank (N ^ 2) = 1`，写出 `N` 的一个 Jordan 标准形。

本文件抽取题面与答案中的基本概念：
- `IsNilpotentMatrix N`：`N` 是幂零矩阵（存在正整数 `k` 使 `N ^ k = 0`）；
- `AreSimilar A B`：`A` 与 `B` 相似（存在可逆矩阵 `P` 使 `A * P = P * B`）；
- `jordan F`：答案给出的 Jordan 标准形候选 `J_3(0) ⊕ J_2(0)`（上对角线为 `1`）。
-/

/-- `N ∈ M_5(F)` 是幂零矩阵：存在正整数 `k : ℕ` 使得 `N ^ k = 0`，
其中 `N ^ k` 是矩阵乘法下的幂（零矩阵取 `k = 1` 即可）。 -/
def IsNilpotentMatrix.{u} {F : Type u} [Field F] (N : Matrix (Fin 5) (Fin 5) F) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

/-- 域 `F` 上 `n × n` 矩阵 `A` 与 `B` 相似：存在可逆矩阵 `P : Matrix (Fin n) (Fin n) F`
（即 `P.det ≠ 0`）使得 `A * P = P * B`（等价于 `A = P * B * P⁻¹`）。 -/
def AreSimilar.{u} {F : Type u} [Field F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) F, P.det ≠ 0 ∧ A * P = P * B

/-- 第 2-A 题答案给出的 Jordan 标准形候选 `jordan F`：对角块依次为 `3` 阶幂零
Jordan 块 `J_3(0)` 与 `2` 阶幂零 Jordan 块 `J_2(0)`，即 `J_3(0) ⊕ J_2(0)`，
上对角线（超对角线）元素为 `1`：
```
jordan F = [[0, 1, 0, 0, 0],
            [0, 0, 1, 0, 0],
            [0, 0, 0, 0, 0],
            [0, 0, 0, 0, 1],
            [0, 0, 0, 0, 0]]
```
块次序可以交换（`J_2(0) ⊕ J_3(0)` 与它相似）；这里取 `J_3` 在前、`J_2` 在后。
该矩阵自身幂零，且满足 `(jordan F).rank = 3` 与 `((jordan F) ^ 2).rank = 1`。 -/
def jordan.{u} (F : Type u) [Field F] : Matrix (Fin 5) (Fin 5) F :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]

end

end awesome_exams.ma111.midterm.y2022_spring.p2_a
