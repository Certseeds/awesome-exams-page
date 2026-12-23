module

public import awesome_exams.ma107.final.y2020_fall.p5.defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p5

@[expose] public section

/-!
# 2020 秋 高等代数 I 期末 第 5 题

设 `V` 是域 `K` 上的 `n` 维线性空间，`A : V →ₗ[K] V`，`α ∈ V`。

关于题面（回忆版，已同步补全至题面 Markdown）的两点处理：
- 5-1 补上隐含前提 `α ≠ 0`：`α = 0` 时不存在 `k` 使 `α, Aα, …, A^{k-1}α` 线性无关；
- 5-1 去掉「`a_0, …, a_{k-1}` 不全为 0」的要求：`A = 0`、`α ≠ 0` 时只能取 `k = 1`、`a_0 = 0`，
  该要求不成立；而线性关系 `∑ a_i A^i α - A^k α = 0` 本身已非平凡（`A^k α` 的系数为 `-1`）。
  若额外要求 `A^k α ≠ 0`（例如 `A` 可逆），则 `a_i` 自动不全为 0。
-/

/-- 第 5-1 题：存在 `k ∈ [1, n]` 与 `a : Fin k → K`，使 `α, Aα, …, A^{k-1}α` 线性无关且
`A^k α = ∑_i a_i A^i α`。 -/
abbrev p5_1_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) (α : V), α ≠ 0 →
    ∃ k : ℕ, ∃ a : Fin k → K, IsCyclicData A α k a

/-- 第 5-2 题：`M = ⟨α, Aα, …, A^{k-1}α⟩` 是 `A`-不变子空间，且 `A|_M` 在基
`α, Aα, …, A^{k-1}α` 下的矩阵是友矩阵 `companionMatrix a`，即
`A(A^j α) = ∑_i (companionMatrix a)_{ij} · A^i α`。 -/
abbrev p5_2_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) (α : V) (k : ℕ) (a : Fin k → K), IsCyclicData A α k a →
    (∀ x ∈ cyclicSubspace A α k, A x ∈ cyclicSubspace A α k) ∧
      (∀ j : Fin k, A ((A ^ (j : ℕ)) α) =
        ∑ i : Fin k, companionMatrix a i j • ((A ^ (i : ℕ)) α))

/-- 第 5-3 题：`|λI - B| = λ^k - a_{k-1}λ^{k-1} - ⋯ - a_0`，即友矩阵 `B` 的特征多项式为
`X^k - ∑_i a_i X^i`。 -/
abbrev p5_3_stmt : Prop :=
  ∀ {K : Type*} [Field K] {k : ℕ} (a : Fin k → K),
    (companionMatrix a).charpoly =
      (Polynomial.X : Polynomial K) ^ k -
        ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ (i : ℕ)

/-- 第 5-4 题：若 `f` 是 `A` 的特征多项式，则 `f(A) = 0`（Cayley–Hamilton 定理）。 -/
abbrev p5_4_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) (f : Polynomial K), f = A.charpoly → Polynomial.aeval A f = 0

end

end awesome_exams.ma107.final.y2020_fall.p5
