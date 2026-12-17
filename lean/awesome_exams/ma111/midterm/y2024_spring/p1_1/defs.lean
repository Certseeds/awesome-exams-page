module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p1_1

@[expose] public section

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

end

end awesome_exams.ma111.midterm.y2024_spring.p1_1
