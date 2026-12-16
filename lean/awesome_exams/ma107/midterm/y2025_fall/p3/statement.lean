module

public import awesome_exams.ma107.midterm.y2025_fall.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p3

open scoped Matrix

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 3 题

设 $V = M_2(\mathbb{R})$，$A = \begin{bmatrix} 1 & -3 \\ -1 & 5 \end{bmatrix}$，
$T : V \to V,\ X \mapsto A X$，$B = (b_1, b_2, b_3, b_4)$ 为题设有序基；
相关对象由 `defs.lean` 给出。本文件把题面 (i)(ii) 两问精确形式化为两个 `Prop`：
- `p3_1_stmt`：$T$ 在基 $B$ 下的矩阵表示 $T_B$（按列约定定义）等于题设求得的
  显式 $4 \times 4$ 矩阵，且对任意 $X \in V$，$T(X)$ 的 $B$-坐标等于 $T_B$
  乘以 $X$ 的 $B$-坐标；
- `p3_2_stmt`：$T$ 的核 $\operatorname{Ker}(T) = \{0\}$（仅含零矩阵）。
-/

/-- 第 3(i) 题：$T$ 在有序基 $B$ 下的矩阵表示（第 $j$ 列为 $T(b_j)$ 的 $B$-坐标）等于
题设求得的显式 $4 \times 4$ 矩阵；并且对每个 $X \in V$，坐标向量满足
$\operatorname{coordB}(T(X)) = T_B \, \operatorname{coordB}(X)$。 -/
abbrev p3_1_stmt : Prop :=
  T_B = !![2, 1, -6, 3; 0, 1, 0, -3; -1, -1, 4, 0; 0, -1, 0, 5] ∧
    ∀ X : V, coordB (T X) = T_B *ᵥ coordB X

/-- 第 3(ii) 题：$T$ 的核为单点集 $\{0\}$，即对任意 $X \in V$，
$T(X) = 0$ 当且仅当 $X = 0$（等价地，$\operatorname{Ker}(T) = \{0\}$）。 -/
abbrev p3_2_stmt : Prop :=
  kerT = {0}

end

end awesome_exams.ma107.midterm.y2025_fall.p3
