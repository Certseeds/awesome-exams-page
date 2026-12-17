module

public import awesome_exams.ma111.midterm.y2024_spring.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_1

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 一 1-1

设 $k$ 为域，$\operatorname{FinVect}_k$ 为 $k$ 上所有有限维向量空间的收集，
并令 $S := \operatorname{FinVect}_k$（`defs.lean` 中用 `FinVect K` 打包有限维
$K$-向量空间，并以 `S K` 记 $S$）。

在 $S \times S$ 上定义关系 $\sim$：对 $(V, W), (V', W') \in S \times S$，
$(V, W) \sim (V', W')$ 当且仅当 $V \oplus W' \cong V' \oplus W$
（`defs.lean` 中 `rel K`；直和 `sum` 取乘积载体，$\cong$ 由 $K$-线性同构 `Iso`
表示）。

本题要证明 $\sim$ 是 $S \times S$ 上的等价关系，即：
1. 自反性：对任意 $a \in S \times S$，$a \sim a$；
2. 对称性：对任意 $a, b \in S \times S$，$a \sim b \implies b \sim a$；
3. 传递性：对任意 $a, b, c \in S \times S$，
   $a \sim b \implies b \sim c \implies a \sim c$。
-/

/-- 2024 春 高等代数 II 期中 一 1-1：对任意域 $k$（`K : Type u`），
定义在 $S \times S$（$S := \operatorname{FinVect}_k$）上的关系
$(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$ 是等价关系
（自反、对称、传递），即 `Equivalence (rel K)`。 -/
abbrev p1_1_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K], Equivalence (rel K)

end

end awesome_exams.ma111.midterm.y2024_spring.p1_1
