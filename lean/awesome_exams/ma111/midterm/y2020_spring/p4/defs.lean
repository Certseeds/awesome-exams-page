module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p4

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 4 题：定义

题面：假设 $A \in M_5(\mathbb{C})$ 在 $\mathbb{C}$ 中仅有的特征值是 $0$ 和 $1$，并且 $A$ 的
最小多项式次数是 $3$。写出 $A$ 的 Jordan 标准形所有可能的形式。
（若某些形式只有 Jordan 块排序不同，可以只写其中的一个。）

本题的形式化对象：

- `jordanBlock n a`：`n` 阶 Jordan 块 $J_n(a)$。本题只用到 $J_1(0) = (0)$、$J_2(0)$、
  $J_1(1) = (1)$、$J_2(1)$ 这四种块。
- `candidate i`（`i : Fin 8`）：按“所有 $0$ 特征值块在前、$1$ 特征值块在后”的规范顺序
  排列的 $8$ 个候选 Jordan 标准形（$5 \times 5$ 复矩阵）：
  0. $J_1(0) \oplus J_2(1) \oplus J_2(1)$
  1. $J_1(0) \oplus J_2(1) \oplus J_1(1) \oplus J_1(1)$
  2. $J_1(0) \oplus J_1(0) \oplus J_2(1) \oplus J_1(1)$
  3. $J_1(0) \oplus J_1(0) \oplus J_1(0) \oplus J_2(1)$
  4. $J_2(0) \oplus J_1(1) \oplus J_1(1) \oplus J_1(1)$
  5. $J_2(0) \oplus J_1(0) \oplus J_1(1) \oplus J_1(1)$
  6. $J_2(0) \oplus J_2(0) \oplus J_1(1)$
  7. $J_2(0) \oplus J_1(0) \oplus J_1(0) \oplus J_1(1)$
- `AreSimilar A B`：矩阵相似（存在可逆矩阵 `P` 使 `P⁻¹ * A * P = B`）。
- `Admissible A`：题面条件，即 `A` 的特征值恰为 `0` 与 `1`（二者都出现），且最小多项式
  次数为 `3`。

矩阵元素按标准行/列约定 `(M)_{i,j} = M i j`（`i` 为行指标、`j` 为列指标），
`Fin 5` 的指标取 `0, 1, 2, 3, 4`。
-/

/-- `n` 阶 Jordan 块 `J_n(a)`：主对角线 `(i, i)` 全为 `a`，上对角线 `(i, i + 1)` 全为 `1`
（即 `j = i + 1`），其余位置为 `0`。 -/
def jordanBlock (n : ℕ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then a else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- 第 4 题的 `8` 个候选 Jordan 标准形，按“所有 `0` 特征值块在前、`1` 特征值块在后”的规范
顺序排列。`candidate i`（`i : Fin 8`）是列表中的第 `i + 1` 个形式（`i = 0, …, 7` 依次对应
模块文档里列出的 0.–7.）。每个 `candidate i` 都是对应 Jordan 块的块对角矩阵
$J_{k_1}(0) \oplus \cdots \oplus J_{k_r}(1)$，行/列指标顺序与块的书写顺序一致。 -/
def candidate : Fin 8 → Matrix (Fin 5) (Fin 5) ℂ :=
  ![ !![0, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1],
     !![0, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
     !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
     !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1],
     !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
     !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
     !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1],
     !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1] ]

/-- 矩阵相似：`AreSimilar A B` 表示存在可逆矩阵 `P`（`P.det ≠ 0`）使得 `A * P = P * B`。
在 `P.det ≠ 0` 下这与 `P⁻¹ * A * P = B` 等价（`A * P = P * B` 两边左乘 `P⁻¹` 得
`P⁻¹ * A * P = B`；反向则两边右乘 `P`），即相似变换把 `A` 变为 `B`
（方向为 `P⁻¹ A P = B`，而非 `P A P⁻¹ = B`）。 -/
def AreSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ A * P = P * B

/-- 第 4 题的题面条件“`A` 在 `ℂ` 中仅有的特征值是 `0` 和 `1`，并且 `A` 的最小多项式次数是
`3`”，其中 `A` 是 `5 × 5` 复矩阵：

- `A.charpoly.IsRoot 0`：`0` 是 `A` 的特征多项式 `A.charpoly` 的根，即 `0` 是特征值；
- `A.charpoly.IsRoot 1`：`1` 是特征值（与上一条一起表示 `0`、`1` 都出现）；
- `∀ x : ℂ, A.charpoly.IsRoot x → x = 0 ∨ x = 1`：特征多项式的根只有 `0` 和 `1`，
  即仅有这两个特征值；
- `(minpoly ℂ A).natDegree = 3`：把 `A` 视为 `ℂ`-代数 `Matrix (Fin 5) (Fin 5) ℂ` 中的元素，
  其最小多项式 `minpoly ℂ A` 的次数为 `3`。 -/
def Admissible (A : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  A.charpoly.IsRoot 0 ∧ A.charpoly.IsRoot 1 ∧
    (∀ x : ℂ, A.charpoly.IsRoot x → x = 0 ∨ x = 1) ∧
    (minpoly ℂ A).natDegree = 3

end

end awesome_exams.ma111.midterm.y2020_spring.p4
