module

public import awesome_exams.ma111.midterm.y2022_spring.p2_a.defs
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p2_a

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 2-A 题

题面：设 `N` 为 `5` 阶幂零矩阵，其中 `rank(N) = 3`、`rank(N ^ 2) = 1`，
写出 `N` 的一个 Jordan 标准形。

参考答案：Jordan 块大小和为 `5`，块数 `k = dim ker N = 5 - rank N = 2`；
`rank(N ^ 2) = 1` 排除分拆 `(4, 1)`（其 `rank(N ^ 2) = 2`），符合分拆 `(3, 2)`；
故 `N ~ J_3(0) ⊕ J_2(0)`。本文件断言：任意这样的 `N` 都与 `defs.lean` 中显式给出的
Jordan 标准形 `jordan = J_3(0) ⊕ J_2(0)` 相似（块次序可交换）。
-/

/-- 第 2 题 (2-A)（简答题）：对任意域 `F`：
1. 候选 Jordan 标准形 `jordan F = J_3(0) ⊕ J_2(0)` 本身是幂零矩阵，且满足
   `(jordan F).rank = 3` 与 `((jordan F) ^ 2).rank = 1`；
2. 任意 `N ∈ M_5(F)` 若幂零且满足 `rank N = 3`、`rank (N ^ 2) = 1`，则与 `jordan F` 相似。 -/
abbrev p2_a_stmt.{u} : Prop :=
  ∀ (F : Type u) [Field F],
    (IsNilpotentMatrix (jordan F) ∧ (jordan F).rank = 3 ∧ ((jordan F) ^ 2).rank = 1) ∧
    (∀ N : Matrix (Fin 5) (Fin 5) F, IsNilpotentMatrix N → N.rank = 3 → (N ^ 2).rank = 1 →
      AreSimilar N (jordan F))

end

end awesome_exams.ma111.midterm.y2022_spring.p2_a
