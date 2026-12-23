module

public import awesome_exams.ma111.midterm.y2024_spring.p8.defs
public import Mathlib.LinearAlgebra.Basis.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p8

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 8 题：命题

题面：设 $M = k^n$ 为 $k$-模（$k$ 为 $2$ 可逆的域），$e_1, \dots, e_n$ 为标准基，
且 $\langle e_i, e_j \rangle = j - i$（$1 \le i \le j \le n$）。

- **8-1**：$n = 5$ 且 $M$ 对称。求 $M$ 的一组显式基，使 Gram 矩阵为对角矩阵。
  对称性迫使下三角取 $\langle e_i, e_j \rangle = |j - i|$
  （`gSym` / `bilSym`，见 `defs.lean`）。本文件形式化为 `p8_1_stmt`：
  对任意域 $K$、$(2 : K) \neq 0$（即 $2$ 在 $K$ 中可逆），显式向量组 `explicitBasisSym K`
  构成 $K^5$ 的一组基，且对所有 $i \neq j$ 有 $\langle f_i, f_j \rangle = 0$，即 Gram 矩阵
  为对角矩阵。
- **8-2**：$n = 5$ 且 $M$ 交错。求 $M$ 的一组显式基，使 Gram 矩阵为分块对角矩阵，
  每块为 $2 \times 2$ 交错块（对角 $0$、反对角 $\pm 1$）或 $1 \times 1$ 零块。
  交错性迫使 $\langle e_i, e_j \rangle = j - i$（`gAlt` / `bilAlt`）。
  本文件形式化为 `p8_2_stmt`：对任意域 $K$、$(2 : K) \neq 0$，显式向量组
  `explicitBasisAlt K` 构成 $K^5$ 的一组基，且其 Gram 矩阵逐项等于 `blockAlt K`，
  即一个 $2 \times 2$ 交错块 $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$
  与 $3$ 个 $1 \times 1$ 零块的分块对角矩阵。块次序可换（基可重排、变号），
  固定 `blockAlt` 的形状不失一般性。

## 参考结论（非命题内容，供证明 / 校验参考）

- 8-1 可取 $f_0 = e_0 - e_1$、$f_1 = e_1 - e_2$、$f_2 = e_2 - e_3$、
  $f_3 = e_3 - e_4$、$f_4 = e_0 + e_4$；其坐标矩阵行列式为 $2$（故需
  $2 \neq 0$ 才是基），Gram 矩阵为 $\mathrm{diag}(-2, -2, -2, -2, 8)$，
  特别地为对角矩阵。
- 8-2 可取 $g_0 = e_0$、$g_1 = e_1$、$w_0 = e_0 - 2e_1 + e_2$、
  $w_1 = e_1 - 2e_2 + e_3$、$w_2 = e_2 - 2e_3 + e_4$；其坐标矩阵行列式为 $1$
  （对任意域都是基），Gram 矩阵恰为 `blockAlt`。
-/

/-- 第 8-1 题（symmetric，$n = 5$）：对任意域 $K$ 且 $(2 : K) \neq 0$
（即 $2$ 可逆），在 $K^5$（标准基 $e_i = \mathrm{Pi.single}\, i\, 1$，
$i = 0, \dots, 4$）上考虑由 $\langle e_i, e_j \rangle = |j - i|$ 定义的
对称双线性型 `bilSym`；显式向量组 `explicitBasisSym K` 构成 $K^5$ 的一组基，
且其 Gram 矩阵为对角矩阵，即对所有 $i \neq j$ 有
`bilSym K (explicitBasisSym K i) (explicitBasisSym K j) = 0`。

题面所述 “$M$ symmetric” 即双线性型对称；题面只给出上三角
$\langle e_i, e_j \rangle = j - i$（$i \le j$），对称性唯一迫使
$\langle e_i, e_j \rangle = |j - i|$（见 `defs.lean` 的 `gSym`）。 -/
abbrev p8_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
    (∃ b : Module.Basis (Fin 5) K (Fin 5 → K),
      ∀ i : Fin 5, b i = explicitBasisSym K i) ∧
    (∀ i j : Fin 5, i ≠ j →
      bilSym K (explicitBasisSym K i) (explicitBasisSym K j) = 0)

/-- 第 8-2 题（alternating，$n = 5$）：对任意域 $K$ 且 $(2 : K) \neq 0$
（即 $2$ 可逆），在 $K^5$（标准基 $e_i = \mathrm{Pi.single}\, i\, 1$，
$i = 0, \dots, 4$）上考虑由 $\langle e_i, e_j \rangle = j - i$ 定义的
交错双线性型 `bilAlt`；显式向量组 `explicitBasisAlt K` 构成 $K^5$ 的一组基，
且其 Gram 矩阵逐项等于 `blockAlt K`，即
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \oplus 0_3$
（一个 $2 \times 2$ 交错块，其对角元为 $0$、反对角元为 $\pm 1$；加上三个
$1 \times 1$ 零块）。

题面所述 “$M$ alternating” 即双线性型交错；题面只给出上三角
$\langle e_i, e_j \rangle = j - i$（$i \le j$），交错性（$\langle x, x \rangle = 0$）
唯一迫使 $\langle e_j, e_i \rangle = -\langle e_i, e_j \rangle$，即
$\langle e_i, e_j \rangle = j - i$ 对所有 $i, j$（见 `defs.lean` 的 `gAlt`）。 -/
abbrev p8_2_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K], (2 : K) ≠ 0 →
    (∃ b : Module.Basis (Fin 5) K (Fin 5 → K),
      ∀ i : Fin 5, b i = explicitBasisAlt K i) ∧
    (∀ i j : Fin 5,
      bilAlt K (explicitBasisAlt K i) (explicitBasisAlt K j) = blockAlt K i j)

/-- 第 8 题整题：8-1（对称情形下 Gram 矩阵对角化）与 8-2（交错情形下 Gram 矩阵
化为标准分块对角形 `blockAlt`）的合取。 -/
abbrev p8_stmt.{u} : Prop :=
  p8_1_stmt.{u} ∧ p8_2_stmt.{u}

end

end awesome_exams.ma111.midterm.y2024_spring.p8
