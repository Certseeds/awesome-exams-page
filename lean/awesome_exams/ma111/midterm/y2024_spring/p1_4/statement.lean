module

public import awesome_exams.ma111.midterm.y2024_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_4

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 一 1-4

设 $k$ 为域，$S := \operatorname{FinVect}_k$（`FinVect K` 打包 $k$ 上所有有限维
向量空间，以 `S K` 记 $S$），$\sim$ 为 $S \times S$ 上由
$(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$ 定义的关系
（`defs.lean` 中的 `rel`）。在 $S \times S$ 上定义运算
$$
(V, W) \otimes (V', W') := \bigl((V \otimes V') \oplus (W \otimes W'),\;
  (V \otimes W') \oplus (V' \otimes W)\bigr),
$$
对应 `defs.lean` 中的 `tensorPair`（各张量积是 $k$ 上张量积，由 Mathlib 的
`TensorProduct` 给出，即 `tensor`）。

由 1-1、1-2：$\sim$ 是等价关系；商 $S \times S / {\sim}$ 由不变量
$\operatorname{invariant} K p = \dim_k p.1 - \dim_k p.2 \in \mathbb{Z}$ 完全分类，
每个等价类有唯一的区分代表元 `rep K d`（$d \ge 0$ 时 $(k^d, 0)$，
$d < 0$ 时 $(0, k^{-d})$）。

本题 1-4 要证明：
1. **well-defined**：若 $p \sim p'$ 且 $q \sim q'$，则
   $p \otimes q \sim p' \otimes q'$，即 $\otimes$ 关于 $\sim$ 的替换不变，
   从而在商 $S \times S / {\sim}$ 上诱导 well-defined 的映射（第一合取）；
2. **显式描述（整数乘法）**：该诱导映射在代表元层面就是整数乘法：
   - 用不变量表示：$\operatorname{invariant} K (p \otimes q)
     = \operatorname{invariant} K p \cdot \operatorname{invariant} K q$
     （第二合取，`invariant K (tensorPair K p q) = invariant K p * invariant K q`）；
   - 用 1-2 的区分代表元表示：对任意 $p, q \in S \times S$，
     $p \otimes q$ 与区分代表元 `rep K (invariant K p * invariant K q)` 等价
     （第三合取）；特别地，对区分代表元 `rep K d`、`rep K e` 有
     $\operatorname{rep} d \otimes \operatorname{rep} e \sim \operatorname{rep}(d \cdot e)$
     （因为 `invariant K (rep K d) = d`）。
-/

/-- 2024 春 高等代数 II 期中 一 1-4：对任意域 $k$（`K : Type u`），在
$S \times S$（$S := \operatorname{FinVect}_k$）上定义张量积运算
$$
(V, W) \otimes (V', W') := \bigl((V \otimes V') \oplus (W \otimes W'),\;
  (V \otimes W') \oplus (V' \otimes W)\bigr)
$$
（`tensorPair`）。则：
1. $\otimes$ 是 $\sim$-相容的：
   `rel K p p' → rel K q q' → rel K (tensorPair K p q) (tensorPair K p' q')`，
   从而在商 $S \times S / {\sim}$ 上诱导 well-defined 的映射；
2. 不变量在张量积下相乘：
   `invariant K (tensorPair K p q) = invariant K p * invariant K q`；
3. 该诱导映射可用 1-2 的区分代表元 `rep` 显式描述：对任意 $p, q \in S \times S$，
   `tensorPair K p q` 与 `rep K (invariant K p * invariant K q)` 等价
   （即商上映射在代表元层面为整数乘法；特别地
   `rep K d ⊗ rep K e ~ rep K (d * e)`）。 -/
abbrev p1_4_stmt.{u} : Prop :=
  ∀ (K : Type u) [Field K],
    (∀ p p' q q' : S K × S K, rel K p p' → rel K q q' →
      rel K (tensorPair K p q) (tensorPair K p' q')) ∧
    (∀ p q : S K × S K,
      invariant K (tensorPair K p q) = invariant K p * invariant K q) ∧
    (∀ p q : S K × S K,
      rel K (tensorPair K p q) (rep K (invariant K p * invariant K q)))

end

end awesome_exams.ma111.midterm.y2024_spring.p1_4
