module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_2

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 一 1-2：定义

题面（与 1-1 共用）：设 $k$ 为域，$\operatorname{FinVect}_k$ 为 $k$ 上所有有限维
向量空间的收集，令 $S := \operatorname{FinVect}_k$。在 $S \times S$ 上定义关系
$$
(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W .
$$
1-2 要求计算 $S \times S / {\sim}$：找出所有等价类，并为每个等价类给出一个
代表元（distinguished representative）。

本文件给出题面对象与 1-2 结论所用的记号：

- `FinVect K` 与 `S K`：域 $K$ 上有限维向量空间的打包类型（$K$ 对应题面的 $k$）；
- `sum K V W`：直和 $V \oplus W$，载体取乘积类型 `V.carrier × W.carrier`；
- `Iso K V W`：$V \cong W$，即存在 $K$-线性等价 `V.carrier ≃ₗ[K] W.carrier`；
- `rel K`：题面关系 $\sim$，`rel K p q` 即 $p.1 \oplus q.2 \cong q.1 \oplus p.2$；
- `invariant K p`：不变量 $\dim_K V - \dim_K W \in \mathbb{Z}$，其中 $p = (V, W)$；
- `std K n`：标准 $n$ 维空间 $k^n$，载体为 `Fin n → K`；
- `rep K z`：整数 $z \in \mathbb{Z}$ 对应的 distinguished representative，
  $z \ge 0$ 时为 $(k^z, 0)$，$z < 0$ 时为 $(0, k^{-z})$。
-/

/-- 域 $k$ 上有限维向量空间的打包类型：一个载体类型 `carrier : Type u`
连同其加法交换群结构、$k$-模结构与有限维性。题面中的
$\operatorname{FinVect}_k$ 即 `FinVect K`（此处的域 `K` 对应题面的 $k$）。 -/
structure FinVect.{u} (K : Type u) [Field K] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module K carrier]
  [finiteDimensional : FiniteDimensional K carrier]

attribute [instance] FinVect.addCommGroup FinVect.module FinVect.finiteDimensional

/-- 题面中的集合 $S := \operatorname{FinVect}_k$：域 $k$ 上所有有限维向量空间
构成的类型（每个元素 `V : S K` 是一个打包的有限维 $K$-向量空间，
`V.carrier` 是其底层类型）。这里 `S K` 与 `FinVect K` 定义上相同。 -/
abbrev S.{u} (K : Type u) [Field K] : Type (u + 1) := FinVect K

/-- 两个有限维 $k$-向量空间的直和 $V \oplus W$：载体取乘积类型
`V.carrier × W.carrier`，$K$-向量空间结构逐分量给出（有限维性对乘积封闭，
故仍是有限维 $K$-向量空间）。对有限维向量空间，这就是外直和。 -/
def sum.{u} (K : Type u) [Field K] (V W : FinVect K) : FinVect K where
  carrier := V.carrier × W.carrier

/-- 两个有限维 $k$-向量空间同构：存在一个 $K$-线性等价
`V.carrier ≃ₗ[K] W.carrier`（即 `Nonempty` 该类型）。 -/
def Iso.{u} (K : Type u) [Field K] (V W : FinVect K) : Prop :=
  Nonempty (V.carrier ≃ₗ[K] W.carrier)

/-- 题面定义在 $S \times S$ 上的关系 $\sim$：对 $p = (V, W)$ 与
$q = (V', W')$（即 `p.1` 为 $V$、`p.2` 为 $W$、`q.1` 为 $V'$、`q.2` 为 $W'$），
`rel K p q` 表示 $V \oplus W' \cong V' \oplus W$。 -/
def rel.{u} (K : Type u) [Field K] (p q : S K × S K) : Prop :=
  Iso K (sum K p.1 q.2) (sum K q.1 p.2)

/-- 1-2 结论中的不变量：对 $p = (V, W) \in S \times S$，
`invariant K p` 是 $K$-维数之差 $\dim_K V - \dim_K W \in \mathbb{Z}$。
`Module.finrank K` 返回 $\mathbb{N}$ 中的维数（`FinVect` 的 `FiniteDimensional`
实例保证其为通常的有限维数），随后强制转换为 $\mathbb{Z}$ 再做减法。
1-2 的结论即：`rel K p q ↔ invariant K p = invariant K q`，因此等价类恰为
`invariant K : S K × S K → ℤ` 的纤维，商 $S \times S / {\sim}$ 与 $\mathbb{Z}$ 双射。 -/
noncomputable def invariant.{u} (K : Type u) [Field K] (p : S K × S K) : ℤ :=
  (Module.finrank K p.1.carrier : ℤ) - (Module.finrank K p.2.carrier : ℤ)

/-- 标准 $n$ 维 $K$-向量空间 $k^n$：载体为函数空间 `Fin n → K`（逐点加法与数乘），
有限维性由 `Fin n` 是有限类型给出（实例 `finiteDimensional_pi`）。
在代表元中，`std K d` 用于表示 $k^d$，`std K 0`（载体 `Fin 0 → K`，零空间）
用于表示 $0$。 -/
def std.{u} (K : Type u) [Field K] (n : ℕ) : S K where
  carrier := Fin n → K

/-- 整数 $z \in \mathbb{Z}$ 对应的 distinguished representative：
- 当 $z \ge 0$ 时取 $(k^z, 0)$，即 `(std K z.toNat, std K 0)`；
- 当 $z < 0$ 时取 $(0, k^{-z})$，即 `(std K 0, std K (-z).toNat)`。

其中 `std K 0` 表示零空间，`z.toNat` 与 `(-z).toNat` 为 $\mathbb{Z}$ 到 $\mathbb{N}$
的非负截断（恰在各自分支中 $z \ge 0$、$-z > 0$，故截断不丢失信息）。
`rep K z` 的不变量为 `z`，且每个 $p \in S \times S$ 都与
`rep K (invariant K p)` 等价；故 `rep` 是商 $S \times S / {\sim} \simeq \mathbb{Z}$
的一个截面（每个等价类的代表元）。 -/
def rep.{u} (K : Type u) [Field K] (z : ℤ) : S K × S K :=
  if 0 ≤ z then (std K z.toNat, std K 0) else (std K 0, std K (-z).toNat)

end

end awesome_exams.ma111.midterm.y2024_spring.p1_2
