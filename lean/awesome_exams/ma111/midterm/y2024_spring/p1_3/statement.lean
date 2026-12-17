module

public import awesome_exams.ma111.midterm.y2024_spring.p1_3.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_3

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 一 1-3

设 $k$ 为域，$S := \operatorname{FinVect}_k$（`FinVect K` 打包 $k$ 上所有有限维
向量空间，以 `S K` 记 $S$），$\sim$ 为 $S \times S$ 上由
$(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$ 定义的关系
（`defs.lean` 中的 `rel`）。在 $S \times S$ 上定义运算
$$
(V, W) \oplus (V', W') := (V \oplus V', W \oplus W'),
$$
对应 `defs.lean` 中的 `addPair`：`addPair K p q = (sum K p.1 q.1, sum K p.2 q.2)`。

由 1-1、1-2：$\sim$ 是等价关系；商 $S \times S / {\sim}$ 由不变量
$\operatorname{invariant} K p = \dim_k p.1 - \dim_k p.2 \in \mathbb{Z}$ 完全分类，
每个等价类有唯一的区分代表元 `rep K d`（$d \ge 0$ 时 $(k^d, 0)$，
$d < 0$ 时 $(0, k^{-d})$）。

本题 1-3 要证明两件事：
1. **well-defined**：若 $p \sim p'$ 且 $q \sim q'$，则 $p \oplus q \sim p' \oplus q'$，
   即 $\oplus$ 关于 $\sim$ 的替换不变（从而可在商 $S \times S / {\sim}$ 上诱导映射；
   第一合取）；
2. **显式描述**：用 1-2 的代表元描述该诱导映射。对任意 $p, q \in S \times S$，
   `addPair K p q` 与区分代表元 `rep K (invariant K p + invariant K q)` 等价
   （第二合取）。也就是说，商上的诱导映射在代表元层面就是“不变量相加再取
   区分代表元”，即整数加法 $d + e$：特别地，对代表元
   `rep K d`、`rep K e` 有 `rep K d ⊕ rep K e ~ rep K (d + e)`
   （因为 `invariant K (rep K d) = d`）。这与题面“对每个区分代表元
   $(V, W), (V', W')$，找出区分代表元 $(V'', W'')$ 使
   $(V, W) \oplus (V', W') \sim (V'', W'')$”等价：由第二合取取
   $V''$ 为 `rep (invariant p + invariant q)` 的第一个分量即可。
-/

/-- 2024 春 高等代数 II 期中 一 1-3：对任意域 $k$（`K : Type u`），在
$S \times S$（$S := \operatorname{FinVect}_k$）上定义
$(V, W) \oplus (V', W') := (V \oplus V', W \oplus W')$（`addPair`）。则：
1. $\oplus$ 是 $\sim$-相容的：`rel K p p' → rel K q q' → rel K (addPair K p q) (addPair K p' q')`，
   从而在商 $S \times S / {\sim}$ 上诱导 well-defined 的映射；
2. 该诱导映射可用 1-2 的区分代表元 `rep` 显式描述：对任意 $p, q \in S \times S$，
   `addPair K p q` 与 `rep K (invariant K p + invariant K q)` 等价
   （即商上映射在代表元层面为不变量上的整数加法；特别地
   `rep K d ⊕ rep K e ~ rep K (d + e)`）。 -/
abbrev p1_3_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ p p' q q' : S K × S K, rel K p p' → rel K q q' →
      rel K (addPair K p q) (addPair K p' q')) ∧
    (∀ p q : S K × S K,
      rel K (addPair K p q) (rep K (invariant K p + invariant K q)))

end

end awesome_exams.ma111.midterm.y2024_spring.p1_3
