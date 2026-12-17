module

public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_c

@[expose] public section

/-- `N : Module.End K V` 是幂零变换：存在正整数 `k`，使得 `N ^ k = 0`。
`k` 不要求是最小的幂零指数；零变换取 `k = 1` 即满足。 -/
def IsNilpotentEnd {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ N ^ k = 0

/-- 线性变换 `N : Module.End K V` 是循环的：存在 `v : V`，使轨道
`{N ^ i v | i : ℕ}` 张成整个 `V`，即
`Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) = ⊤`。
其中 `i = 0` 给出 `N ^ 0 v = v`。当 `V` 非零且该张成式等于 `⊤` 时，循环向量 `v` 自动非零。

定义名取 `IsCyclicEnd` 而非 `IsCyclic`，以免与 Mathlib 根命名空间的 `IsCyclic`
（`Pow G ℤ` 上的循环性）在 `unfold`/`simp` 等按名字解析的场合产生歧义。 -/
def IsCyclicEnd {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  ∃ v : V, Submodule.span K (Set.range (fun i : ℕ => (N ^ i) v)) = ⊤

/-- 线性变换 `N : Module.End K V` 的 Jordan 标准形只包含一个 Jordan 块：
存在维数 `n + 1`（与 `finrank K V` 一致）和一组基 `b : Fin (n + 1) → V`（即 `Module.Basis`），
使得 `N` 在该基下的矩阵是单个 Jordan 块 `J_{n+1}(0)`，即链基条件
`N (b 0) = 0` 且 `N (b (i + 1)) = b i`（`i : Fin n`）。

当 `n = 0` 时第二个条件空真，此时 `finrank K V = 1` 且 `N (b 0) = 0`，即 `N` 是
一维空间上的零变换，对应单个 `1 × 1` Jordan 块 `J_1(0)`。链基条件本身蕴含 `N` 幂零。 -/
def HasSingleJordanBlock {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (N : Module.End K V) : Prop :=
  ∃ (n : ℕ) (_hn : Module.finrank K V = n + 1) (b : Module.Basis (Fin (n + 1)) K V),
    N (b 0) = 0 ∧ ∀ i : Fin n, N (b i.succ) = b i.castSucc

end

end awesome_exams.ma111.midterm.y2022_spring.p1_c
