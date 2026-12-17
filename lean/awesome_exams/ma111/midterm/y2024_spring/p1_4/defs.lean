module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.TensorProduct.Finite  -- shake: keep (finite-dimensional tensor instance needed in public `tensor`)

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_4

@[expose] public section

open scoped TensorProduct

/-!
# 2024 春 高等代数 II 期中 一（1-1、1-2 框架）与 1-4 的定义

本文件复刻 1-1、1-2 已建立的对象（`FinVect`、`S`、`sum`、`Iso`、`rel`，以及
1-2 中的不变量 `invariant` 与区分代表元 `rep`），并补充 1-4 在 $S \times S$ 上
定义的运算 `tensorPair`。各推进单元目录相互独立，因此这里给出自包含的定义。

题面：$k$ 为域，$\operatorname{FinVect}_k$ 为 $k$ 上所有有限维向量空间的收集，
$S := \operatorname{FinVect}_k$；在 $S \times S$ 上定义
$(V, W) \sim (V', W') \iff V \oplus W' \cong V' \oplus W$，并在 $S \times S$ 上定义
$$
(V, W) \otimes (V', W') := \bigl((V \otimes V') \oplus (W \otimes W'),\;
  (V \otimes W') \oplus (V' \otimes W)\bigr),
$$
其中各张量积 $V \otimes V'$ 等是 $k$ 上的张量积，由 Mathlib 的
`TensorProduct` 给出（`tensor`），各直和由 `sum` 给出（`tensorPair`）。

1-2 的结论是：商 $S \times S / {\sim}$ 由不变量
$\dim_k V - \dim_k W \in \mathbb{Z}$ 完全分类，每个等价类有唯一的区分代表元
`rep K d`（$d \ge 0$ 时为 $(k^d, 0)$，$d < 0$ 时为 $(0, k^{-d})$）。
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

/-- 1-2 中用来分类等价类的不变量：对 $p = (V, W) \in S \times S$，
`invariant K p` 是整数 $\dim_k V - \dim_k W$。等价类恰好由该整数完全刻画，
且 `rep K d` 是不变量为 $d$ 的等价类的区分代表元。 -/
noncomputable def invariant.{u} (K : Type u) [Field K] (p : S K × S K) : ℤ :=
  (Module.finrank K p.1.carrier : ℤ) - (Module.finrank K p.2.carrier : ℤ)

/-- 标准有限维 $k$-向量空间 $k^n$：载体取函数类型 `Fin n → K`，逐点加法与
数乘给出 $K$-向量空间结构，有限维性由 `Fin n` 有限保证。它用来表示 1-2 中
区分代表元里的 $k^d$。 -/
def std.{u} (K : Type u) [Field K] (n : ℕ) : FinVect K where
  carrier := Fin n → K

/-- 1-2 中每个等价类的区分代表元：对整数 $d \in \mathbb{Z}$，
- 当 $d \ge 0$ 时 `rep K d` 为 $(k^d, 0)$，即 `(std K d.toNat, std K 0)`；
- 当 $d < 0$ 时 `rep K d` 为 $(0, k^{-d})$，即 `(std K 0, std K (-d).toNat)`。

其中 $k^n$ 由 `std K n` 表示。该代表元恰有 `invariant K (rep K d) = d`，
并且每个 $p \in S \times S$ 都与 `rep K (invariant K p)` 等价（1-2 的结论）。 -/
def rep.{u} (K : Type u) [Field K] (d : ℤ) : S K × S K :=
  if 0 ≤ d then (std K d.toNat, std K 0) else (std K 0, std K (-d).toNat)

/-- 两个有限维 $k$-向量空间的张量积 $V \otimes_k W$：载体取 Mathlib 的张量积
`V.carrier ⊗[K] W.carrier`（即 `TensorProduct K V.carrier W.carrier`）。
$V, W$ 都是有限维 $K$-向量空间，张量积的加法交换群、$K$-模结构与有限维性
由 Mathlib 的 `TensorProduct` 实例与 `Module.Finite.tensorProduct` 自动给出
（`FiniteDimensional K (V.carrier ⊗[K] W.carrier)` 是 `Module.Finite` 的
缩写），因此 `tensor K V W` 仍是 `FinVect K` 的对象。 -/
noncomputable def tensor.{u} (K : Type u) [Field K] (V W : FinVect K) : FinVect K where
  carrier := V.carrier ⊗[K] W.carrier

/-- 题面 1-4 在 $S \times S$ 上定义的运算：对 $p = (V, W)$ 与 $q = (V', W')$，
`tensorPair K p q` 表示
$$
(V, W) \otimes (V', W') := \bigl((V \otimes V') \oplus (W \otimes W'),\;
  (V \otimes W') \oplus (V' \otimes W)\bigr),
$$
其中张量积由 `tensor` 给出，直和由 `sum` 给出；即第一分量为
`tensor p.1 q.1 ⊕ tensor p.2 q.2`，第二分量为
`tensor p.1 q.2 ⊕ tensor q.1 p.2`。 -/
noncomputable def tensorPair.{u} (K : Type u) [Field K] (p q : S K × S K) : S K × S K :=
  (sum K (tensor K p.1 q.1) (tensor K p.2 q.2),
    sum K (tensor K p.1 q.2) (tensor K q.1 p.2))

end

end awesome_exams.ma111.midterm.y2024_spring.p1_4
