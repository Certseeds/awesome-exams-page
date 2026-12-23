module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.End

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p8

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 8 题：定义

题面：设 $M$ 为双线性空间，$M = k^n$ 作为 $k$-模（$k$ 为 $2$ 可逆的域），
$e_1, \dots, e_n$ 为标准基，且
$$\langle e_i, e_j \rangle = j - i \qquad (1 \le i \le j \le n).$$

本文件把 $n = 5$ 时两个小问中的双线性型写成矩阵形式。Lean 中用 0-based 指标
`Fin 5`：$e_i$ 对应标准基向量 `Pi.single i 1`（$i = 0, \dots, 4$）；题面 1-based
的 $i$ 对应 Lean 中的 $i - 1$，故题面的 $j - i$ 在 0-based 下仍为
`(j : K) - (i : K)`（因为 $(j+1) - (i+1) = j - i$）。

- **8-1（symmetric）**：双线性型对称。题面只给出上三角 $i \le j$ 的 Gram 值，
  对称性迫使下三角取 $\langle e_i, e_j \rangle = \langle e_j, e_i \rangle$，
  故 Gram 矩阵为 $G^{\mathrm{sym}}_{ij} = |j - i|$（`gSym`）。这是唯一满足
  题面条件与对称性的双线性型；对应双线性型为 `bilSym`。
- **8-2（alternating）**：双线性型交错（反对称）。交错性（$\langle x, x \rangle = 0$）
  迫使 $\langle e_j, e_i \rangle = -\langle e_i, e_j \rangle$，
  故 Gram 矩阵为 $G^{\mathrm{alt}}_{ij} = j - i$（对角为 $0$、反对称；`gAlt`）。
  这是唯一满足题面条件与交错性的双线性型；对应双线性型为 `bilAlt`。

## 定义列表

- `gSym K`：$5 \times 5$ 对称 Gram 矩阵，$G^{\mathrm{sym}}_{ij} = |j - i|$；
- `bilSym K x y`：对称双线性型 $\langle x, y \rangle
  = \sum_{i,j} x_i y_j G^{\mathrm{sym}}_{ij}$；
- `gAlt K`：$5 \times 5$ 交错 Gram 矩阵，$G^{\mathrm{alt}}_{ij} = j - i$
  （$G_{ii} = 0$、$G_{ij} = -G_{ji}$，上三角 $i \le j$ 为 $j - i$）；
- `bilAlt K x y`：交错双线性型 $\langle x, y \rangle
  = \sum_{i,j} x_i y_j G^{\mathrm{alt}}_{ij}$；
- `blockAlt K`：分块对角矩阵
  $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \oplus 0_3$，
  即一个 $2 \times 2$ 交错块（对角 $0$、反对角 $\pm 1$）加 $3$ 个 $1 \times 1$
  零块（指标 $0, 1$ 构成 $2 \times 2$ 块，指标 $2, 3, 4$ 各为 $0$ 块）；
- `explicitBasisSym K`：8-1 给出的显式向量组
  $f_0 = e_0 - e_1, f_1 = e_1 - e_2, f_2 = e_2 - e_3, f_3 = e_3 - e_4, f_4 = e_0 + e_4$；
- `explicitBasisAlt K`：8-2 给出的显式向量组
  $g_0 = e_0, g_1 = e_1, w_0 = e_0 - 2e_1 + e_2, w_1 = e_1 - 2e_2 + e_3, w_2 = e_2 - 2e_3 + e_4$。

## 参考结论（非定义内容，供命题与证明参考）

- **8-1 显式基**：$f_0 = e_0 - e_1$，$f_1 = e_1 - e_2$，$f_2 = e_2 - e_3$，
  $f_3 = e_3 - e_4$，$f_4 = e_0 + e_4$。两两正交：
  $G^{\mathrm{sym}}(f_i, f_j) = 0$（$i \neq j$）；对角元为
  $G^{\mathrm{sym}}(f_0, f_0) = \cdots = G^{\mathrm{sym}}(f_3, f_3) = -2$，
  $G^{\mathrm{sym}}(f_4, f_4) = 8$，即 Gram 矩阵为
  $\mathrm{diag}(-2, -2, -2, -2, 8)$，特别地为对角矩阵。这组向量的坐标
  矩阵行列式为 $2$，当且仅当 $2 \neq 0$（即题设 $2$ 可逆）时为基。
- **8-2 显式基**：$g_0 = e_0$，$g_1 = e_1$，$w_0 = e_0 - 2e_1 + e_2$，
  $w_1 = e_1 - 2e_2 + e_3$，$w_2 = e_2 - 2e_3 + e_4$。则
  $\langle g_0, g_1 \rangle = 1$、$\langle g_1, g_0 \rangle = -1$；
  $w_0, w_1, w_2$ 与所有向量配对为 $0$（因它们的系数和
  $S(w) = \sum_i w_i$ 与加权和 $T(w) = \sum_i i w_i$ 均为 $0$；
  等价地，它们位于核/正交补中），$w_i$ 之间配对也为 $0$。故 Gram 矩阵为
  `blockAlt`：$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \oplus 0_3$
  （$2 \times 2$ 块反对角为 $1, -1$，符合 $\pm 1$；块次序可换）。这组向量的
  坐标矩阵行列式为 $1 \neq 0$，对任意域都是基。
-/

/-- 8-1 的对称 Gram 矩阵 $G^{\mathrm{sym}}$：$G^{\mathrm{sym}}_{ij} = |j - i|$，
即上三角 $i \le j$ 为 $j - i$（题面 1-based 条件
$\langle e_i, e_j \rangle = j - i$ 在 0-based 下的形式），下三角由对称性取
$i - j$。对角元为 $0$。 -/
def gSym.{u} (K : Type u) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  fun i j =>
    if i.val ≤ j.val then ((j.val - i.val : ℕ) : K) else ((i.val - j.val : ℕ) : K)

/-- 8-1 的对称双线性型：$\langle x, y \rangle = \sum_{i,j} x_i y_j
G^{\mathrm{sym}}_{ij}$，其中 $G^{\mathrm{sym}}$ 为 `gSym K`
（$G^{\mathrm{sym}}_{ij} = |j - i|$）。这是满足 $\langle e_i, e_j \rangle =
j - i$（$i \le j$）与对称性的唯一双线性型。 -/
def bilSym.{u} (K : Type u) [Field K] (x y : Fin 5 → K) : K :=
  ∑ i : Fin 5, ∑ j : Fin 5, x i * y j * gSym K i j

/-- 8-2 的交错 Gram 矩阵 $G^{\mathrm{alt}}$：$G^{\mathrm{alt}}_{ij} = j - i$。
对角元为 $0$，且 $G^{\mathrm{alt}}_{ij} = -G^{\mathrm{alt}}_{ji}$；
上三角（$i \le j$）为 $j - i$，与题面 $\langle e_i, e_j \rangle = j - i$
一致，下三角由反对称性取 $j - i$（负值）。 -/
def gAlt.{u} (K : Type u) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  fun i j => (j.val : K) - (i.val : K)

/-- 8-2 的交错双线性型：$\langle x, y \rangle = \sum_{i,j} x_i y_j
G^{\mathrm{alt}}_{ij}$，其中 $G^{\mathrm{alt}}$ 为 `gAlt K`
（$G^{\mathrm{alt}}_{ij} = j - i$）。这是满足 $\langle e_i, e_j \rangle =
j - i$（$i \le j$）与交错性（$\langle x, x \rangle = 0$，等价地
$\langle x, y \rangle = -\langle y, x \rangle$）的唯一双线性型。 -/
def bilAlt.{u} (K : Type u) [Field K] (x y : Fin 5 → K) : K :=
  ∑ i : Fin 5, ∑ j : Fin 5, x i * y j * gAlt K i j

/-- 8-2 的块对角目标 Gram 矩阵：
$G = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \oplus 0_3$，
即指标 $0, 1$ 处为 $2 \times 2$ 交错块（对角 $0$、反对角 $1, -1$），
指标 $2, 3, 4$ 为 $1 \times 1$ 零块。块次序可换（基向量可重排、变号），
固定此形式不失一般性。 -/
def blockAlt.{u} (K : Type u) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then 1
    else if i.val = 1 ∧ j.val = 0 then -1
    else 0

/-- 8-1 的显式基向量坐标表：第 $i$ 行是 $f_i$ 在标准基 $e_0, \dots, e_4$
下的坐标，即 $f_0 = e_0 - e_1$，$f_1 = e_1 - e_2$，$f_2 = e_2 - e_3$，
$f_3 = e_3 - e_4$，$f_4 = e_0 + e_4$。 -/
def explicitBasisSym.{u} (K : Type u) [Field K] : Fin 5 → (Fin 5 → K) :=
  ![![(1 : K), -1, 0, 0, 0],
    ![0, 1, -1, 0, 0],
    ![0, 0, 1, -1, 0],
    ![0, 0, 0, 1, -1],
    ![1, 0, 0, 0, 1]]

/-- 8-2 的显式基向量坐标表：第 $i$ 行是基向量在标准基 $e_0, \dots, e_4$
下的坐标，即 $g_0 = e_0$，$g_1 = e_1$，$w_0 = e_0 - 2e_1 + e_2$，
$w_1 = e_1 - 2e_2 + e_3$，$w_2 = e_2 - 2e_3 + e_4$。 -/
def explicitBasisAlt.{u} (K : Type u) [Field K] : Fin 5 → (Fin 5 → K) :=
  ![![(1 : K), 0, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![1, -2, 1, 0, 0],
    ![0, 1, -2, 1, 0],
    ![0, 0, 1, -2, 1]]

end

end awesome_exams.ma111.midterm.y2024_spring.p8
