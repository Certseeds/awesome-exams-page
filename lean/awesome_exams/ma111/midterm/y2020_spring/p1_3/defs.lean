module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_3

@[expose] public section

/-- `N : Module.End K V` 是幂零变换：存在正整数 `k`，使得 `N ^ k = 0`。 -/
def IsNilpotentEnd {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

/-- `N : Module.End K V` 有循环向量：存在 `v : V`，使轨道
`{N ^ i v | i : ℕ}` 张成整个 `V`，即
`Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) = ⊤`。
其中 `i = 0` 给出 `N ^ 0 v = v`。这里不额外要求 `v ≠ 0`：当 `V` 非零且该张成式等于 `⊤`
时，`v = 0` 会导致张成空间为 `⊥`，故循环向量自动非零。 -/
def HasCyclicVector {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  ∃ v : V, Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) = ⊤

/-- `N : Module.End K V` 是循环的幂零变换：`N` 既是幂零变换（`IsNilpotentEnd N`），
又有循环向量（`HasCyclicVector N`）。

注记：这里“循环”采用标准的循环向量定义。当 `Module.finrank K V = 6` 时，该条件与
“`N` 的幂零指数为 `6`”或“`N` 在某个基下的矩阵为单个 Jordan 块 `J_6(0)`”等价；
但本定义及主命题的假设均不使用这些替代条件。 -/
def IsCyclicNilpotent {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  IsNilpotentEnd N ∧ HasCyclicVector N

end

end awesome_exams.ma111.midterm.y2020_spring.p1_3
