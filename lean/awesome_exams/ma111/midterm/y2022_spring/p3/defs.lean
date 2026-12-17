module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p3

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 3 题：定义

题面：求矩阵
$A = \begin{pmatrix} 0 & 1 & 0 \\ -4 & 4 & 0 \\ -2 & 1 & 2 \end{pmatrix}$
的 Jordan 标准形（不用计算转移矩阵）。

本文件抽取题面与答案中的基本对象：
- `matA`：题面给定的 `3 × 3` 复矩阵 $A$；
- `jordan`：答案给出的 Jordan 标准形 $J = J_2(2) \oplus J_1(2)$（上对角线为 `1`）；
- `AreSimilar`：两个复矩阵相似（存在可逆矩阵 `P` 使 `A * P = P * B`）。
-/

/-- 第 3 题给定的矩阵
$A = \begin{pmatrix} 0 & 1 & 0 \\ -4 & 4 & 0 \\ -2 & 1 & 2 \end{pmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -4, 4, 0; -2, 1, 2]

/-- 答案给出的 `A` 的 Jordan 标准形
$J = J_2(2) \oplus J_1(2)$，即对角块为特征值 `2` 的 `2` 阶 Jordan 块
$J_2(2) = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ 与 `1` 阶 Jordan 块
$J_1(2) = (2)$ 的分块对角矩阵，上对角线（超对角线）元素为 `1`：
```
jordan = [[2, 1, 0],
          [0, 2, 0],
          [0, 0, 2]]
```
块的排列次序可以交换（`J_1(2) ⊕ J_2(2)` 与它相似）；这里取 `J_2(2)` 在前、`J_1(2)` 在后。
`jordan` 本身就是 Jordan 标准形：它是分块对角矩阵 `diag(J_2(2), J_1(2))`。 -/
def jordan : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, 1, 0; 0, 2, 0; 0, 0, 2]

/-- 复 `n × n` 矩阵 `A` 与 `B` 相似：存在可逆矩阵 `P : Matrix (Fin n) (Fin n) ℂ`
（即 `P.det ≠ 0`）使得 `A * P = P * B`（在 `P` 可逆时等价于 `P⁻¹ * A * P = B`，
即相似变换把 `A` 变为 `B`，方向为 `P⁻¹ * A * P = B`）。 -/
def AreSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ A * P = P * B

end

end awesome_exams.ma111.midterm.y2022_spring.p3
