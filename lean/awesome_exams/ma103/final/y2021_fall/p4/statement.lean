module

public import awesome_exams.ma103.final.y2021_fall.p4.defs
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Continuity.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p4

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 4 题

设 `T` 是有限维向量空间 `V` 上的线性算子，`v ∈ V` 非零；
`U = span{v, Tv, T²v, ...}` 为 `v` 生成的 `T`-循环子空间。

题面未指定基域，以下结论对任意域 `K` 成立，故在一般域 `K` 上叙述。
特征多项式采用试卷约定 `det(T - tI) = (-1)^n charpoly(T)`，与 4-c 中的 `(-1)^k` 相符。
-/

/-- 第 4-a 题：`U` 是 `V` 的有限维 `T`-不变子空间。 -/
abbrev p4_a_stmt : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (v : V), v ≠ 0 →
    FiniteDimensional K (cyclicSubspace T v) ∧
      IsInvariantSubspace T (cyclicSubspace T v)

/-- 第 4-b 题：设 `k = dim U`，则 `{v, Tv, ..., T^{k-1}v}` 是 `U` 的基。 -/
abbrev p4_b_stmt : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (v : V), v ≠ 0 →
    ∃ b : Module.Basis (Fin (Module.finrank K (cyclicSubspace T v))) K
        (cyclicSubspace T v),
      ∀ i : Fin (Module.finrank K (cyclicSubspace T v)),
        ((b i : cyclicSubspace T v) : V) = (T ^ (i : ℕ)) v

/-- 第 4-c 题：若 `a_0 v + a_1 Tv + ... + a_{k-1} T^{k-1}v + T^k v = 0`，
则 `T|_U` 的特征多项式为 `(-1)^k (a_0 + a_1 t + ... + a_{k-1} t^{k-1} + t^k)`。
其中不变性见证 `hU` 由第 4-a 题保证。 -/
abbrev p4_c_stmt : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) (v : V), v ≠ 0 →
    ∀ (hU : IsInvariantSubspace T (cyclicSubspace T v))
      (a : Fin (Module.finrank K (cyclicSubspace T v)) → K),
      (∑ i : Fin (Module.finrank K (cyclicSubspace T v)),
          a i • (T ^ (i : ℕ)) v) +
          (T ^ (Module.finrank K (cyclicSubspace T v))) v = 0 →
        examCharpoly (restrictTo T (cyclicSubspace T v) hU) =
          cyclicPoly (Module.finrank K (cyclicSubspace T v)) a

/-- 第 4-d 题（Cayley–Hamilton）：设 `g` 为 `T` 的特征多项式，则 `g(T) = 0`。 -/
abbrev p4_d_stmt : Prop :=
  ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V),
    Polynomial.aeval T (examCharpoly T) = (0 : V →ₗ[K] V)

/-- 第 4 题整题：4-a 至 4-d 的合取。 -/
abbrev p4_stmt : Prop :=
  p4_a_stmt ∧ p4_b_stmt ∧ p4_c_stmt ∧ p4_d_stmt

end

end awesome_exams.ma103.final.y2021_fall.p4
