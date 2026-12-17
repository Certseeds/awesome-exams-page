module

public import awesome_exams.ma111.midterm.y2024_spring.p1_2.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 一 1-2

题面（与 1-1 共用）：设 $k$ 为域，$\operatorname{FinVect}_k$ 为 $k$ 上所有有限维
向量空间的收集，令 $S := \operatorname{FinVect}_k$。在 $S \times S$ 上定义关系
$\sim$ 为
$$
(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W .
$$
（`defs.lean` 中 `FinVect K` 打包有限维 $K$-向量空间，`S K` 即 $S$，`sum K` 为
直和，`Iso K` 为 $K$-线性同构，`rel K` 为 $\sim$。）

1-2 要求计算 $S \times S / {\sim}$：找出所有等价类，并为每个等价类给出一个
代表元（distinguished representative）。其结论为：对 $p = (V, W)$ 与
$q = (V', W')$，
$$
(V, W) \sim (V', W') \iff \dim_k V - \dim_k W = \dim_k V' - \dim_k W' .
$$
即等价类恰由整数 $d = \dim_k V - \dim_k W \in \mathbb{Z}$ 分类，
$S \times S / {\sim}$ 与 $\mathbb{Z}$ 双射；类 $d \ge 0$ 的 distinguished
representative 取 $(k^d, 0)$，类 $d < 0$ 的取 $(0, k^{-d})$。

本文件用三个断言表达上述结论（不显式构造 `Quotient` 对象，而是刻画等价关系
的纤维与截面）：

1. **不变量完全分类等价关系**：`rel K p q ↔ invariant K p = invariant K q`。
   结合 1-1 已证的 `Equivalence (rel K)`，这说明等价类正是
   `invariant K : S K × S K → ℤ` 的纤维，从而 `S K × S K / rel K` 与 `ℤ`
   之间存在由 `invariant K` 诱导的双射。
2. **`rep` 的类标号正确**：对每个 $z \in \mathbb{Z}$，
   `invariant K (rep K z) = z`，即 `rep K z` 位于类 $z$ 中
   （结合第 1 条，这也给出 `invariant K` 的满射性）。
3. **`rep` 是每个等价类的 distinguished representative**：每个
   $p \in S \times S$ 都与 `rep K (invariant K p)` 等价，即 `p` 所在等价类
   的代表元正是 `rep K (invariant K p)`；由于 `rep K z` 的类为 $z$，
   `rep` 是商到 $\mathbb{Z}$ 的双射的一个截面。
-/

/-- 2024 春 高等代数 II 期中 一 1-2：对任意域 $k$（`K : Type u`），计算
$S \times S / {\sim}$（$S := \operatorname{FinVect}_k$，
$(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$），结论为：

1. 等价关系由不变量 `invariant K p = dim V - dim W ∈ ℤ` 完全决定：
   `rel K p q ↔ invariant K p = invariant K q`，故等价类恰为 `invariant K`
   的纤维、$S \times S / {\sim}$ 与 $\mathbb{Z}$ 双射；
2. `rep K z` 是不变量为 $z$ 的 distinguished representative：
   `invariant K (rep K z) = z`；
3. 每个 $p \in S \times S$ 都等价于其代表元 `rep K (invariant K p)`。

这里 `rep K z` 在 $z \ge 0$ 时取 $(k^z, 0)$，在 $z < 0$ 时取 $(0, k^{-z})$。 -/
abbrev p1_2_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ p q : S K × S K, rel K p q ↔ invariant K p = invariant K q) ∧
    (∀ z : ℤ, invariant K (rep K z) = z) ∧
    (∀ p : S K × S K, rel K p (rep K (invariant K p)))

end

end awesome_exams.ma111.midterm.y2024_spring.p1_2
