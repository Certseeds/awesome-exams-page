module

public import Mathlib.LinearAlgebra.BilinearMap

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2024_spring.p7

@[expose] public section

/-!
# 2024 春 高等代数 II 期中 第 7 题：定义

题面：设 $k$ 为整环（integral domain：对 $a, b \in k$，$ab = 0$ 蕴含 $a = 0$ 或
$b = 0$），$M$ 为 $k$-模，$B \in (M, M^*)$，即双线性型 $B : M \to M \to k$
（Lean 中 `B : LinearMap.BilinForm K M`，记作 `B x y`）。称 $B$
- **reflexive（自反）**：对任意 $x, y \in M$，$B(x,y) = 0 \Rightarrow B(y,x) = 0$；
- **symmetric（对称）**：对任意 $x, y \in M$，$B(x,y) = B(y,x)$；
- **alternating（交错）**：对任意 $x \in M$，$B(x,x) = 0$。

本文件定义上述三个谓词：`IsReflexive`、`IsSymmetric`、`IsAlternating`。
它们对任意交换环 $K$ 与任意 $K$-模 $M$ 陈述（不要求整环、不要求有限维）；
整环假设 `[IsDomain K]` 只在 `statement.lean` 的命题中引入，用于 7-1、7-2
中对非零因子的消去。

形式化说明：
- **alternating** 采用标准定义 $\forall x,\ B(x,x) = 0$（与当前题面一致）。
- 这三个谓词与 Mathlib 中 `LinearMap.BilinForm` 的 `IsRefl`（`B.IsRefl`）、
  `IsSymm`（`B.IsSymm`，结构，字段 `eq`）、`IsAlt`（`B.IsAlt`）逐项等价；
  这里按题面命名自定义为 `Prop` 谓词，语义完全一致。
-/

/-- 第 7 题中的 **reflexive**（自反）双线性型：对任意 `x y : M`，
若 `B x y = 0` 则 `B y x = 0`，即 `∀ x y, B x y = 0 → B y x = 0`。
`K` 为交换环，`M` 为 `K`-模（不要求整环、不要求有限维）。 -/
def IsReflexive.{u, v} {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M]
    [Module K M] (B : LinearMap.BilinForm K M) : Prop :=
  ∀ x y : M, B x y = 0 → B y x = 0

/-- 第 7 题中的 **symmetric**（对称）双线性型：对任意 `x y : M`，
`B x y = B y x`，即 `∀ x y, B x y = B y x`。
`K` 为交换环，`M` 为 `K`-模（不要求整环、不要求有限维）。 -/
def IsSymmetric.{u, v} {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M]
    [Module K M] (B : LinearMap.BilinForm K M) : Prop :=
  ∀ x y : M, B x y = B y x

/-- 第 7 题中的 **alternating**（交错）双线性型：采用标准定义
`∀ x : M, B x x = 0`（对任意 $x \in M$，$B(x,x) = 0$）。
`K` 为交换环，`M` 为 `K`-模（不要求整环、不要求有限维）。 -/
def IsAlternating.{u, v} {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M]
    [Module K M] (B : LinearMap.BilinForm K M) : Prop :=
  ∀ x : M, B x x = 0

end

end awesome_exams.ma111.midterm.y2024_spring.p7
