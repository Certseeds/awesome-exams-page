module

public import awesome_exams.ma107.midterm.y2025_fall.p6.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p6

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 6 题

设 `K` 为域，`V` 是 `K` 上的 `n` 维有限维向量空间，`T : V →ₗ[K] V` 是 `V` 上的线性变换。
本文件在共同参数 `(K, V, n, T)` 下形式化题面的四条陈述：

- `p6_i_stmt`：`T` 是可逆变换（`T` 在自同态环 `Module.End K V` 中为可逆元，
  等价于 `T` 是双射）；
- `p6_ii_stmt`：对任意非零向量 `v ∈ V` 有 `T v ≠ 0`；
- `p6_iii_stmt`：对任意一组基 `v₁, …, vₙ`，像 `T v₁, …, T vₙ` 也是一组基；
- `p6_iv_stmt`：对任意直和分解 `V = U ⊕ W`，有 `V = T(U) ⊕ T(W)`。

`p6_stmt` 断言在同一组 `(K, V, n, T)` 下上述四条陈述两两等价；
`p6_1_stmt` 是第 6 题总命题：对任意域 `K`、`n` 维 `K`-向量空间 `V` 以及
`V` 上的线性变换 `T`，四条陈述两两等价（解答中证明 `p6_1 : p6_1_stmt`）。
-/

/-- 第 6 题 (i)：`T` 是可逆变换，即 `T` 是自同态环 `Module.End K V` 中的可逆元
（对线性变换等价于 `T` 是双射，见 `Module.End.isUnit_iff`）。 -/
abbrev p6_i_stmt (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : Prop :=
  IsUnit T

/-- 第 6 题 (ii)：对任意非零向量 `v ∈ V`，`T v ≠ 0`。
（等价地，`T` 的核为 `{0}`，即 `T` 是单射。） -/
abbrev p6_ii_stmt (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : Prop :=
  ∀ v : V, v ≠ 0 → T v ≠ 0

/-- 第 6 题 (iii)：若 `v : Fin n → V` 是 `V` 的一组基（即 `v₁, …, vₙ` 是一组基），
则像族 `fun i => T (v i)`（即 `T v₁, …, T vₙ`）也是 `V` 的一组基。 -/
abbrev p6_iii_stmt (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (n : ℕ) (T : V →ₗ[K] V) : Prop :=
  ∀ v : Fin n → V, IsBasisFamily K V v → IsBasisFamily K V (fun i => T (v i))

/-- 第 6 题 (iv)：对任意子空间 `U, W ≤ V`，若 `V = U ⊕ W`（即 `IsCompl U W`），
则 `V = T(U) ⊕ T(W)`（即 `IsCompl (U.map T) (W.map T)`，其中 `U.map T = T(U)`）。 -/
abbrev p6_iv_stmt (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) : Prop :=
  ∀ U W : Submodule K V, IsCompl U W → IsCompl (U.map T) (W.map T)

/-- 第 6 题四条陈述（在同一 `K, V, n, T` 下）两两等价：
(i) ↔ (ii)、(i) ↔ (iii)、(i) ↔ (iv)、(ii) ↔ (iii)、(ii) ↔ (iv)、(iii) ↔ (iv)。 -/
abbrev p6_stmt (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (n : ℕ) (T : V →ₗ[K] V) : Prop :=
  (p6_i_stmt K V T ↔ p6_ii_stmt K V T) ∧
    (p6_i_stmt K V T ↔ p6_iii_stmt K V n T) ∧
    (p6_i_stmt K V T ↔ p6_iv_stmt K V T) ∧
    (p6_ii_stmt K V T ↔ p6_iii_stmt K V n T) ∧
    (p6_ii_stmt K V T ↔ p6_iv_stmt K V T) ∧
    (p6_iii_stmt K V n T ↔ p6_iv_stmt K V T)

/-- 第 6 题总命题：设 `T` 是域 `K` 上 `n` 维有限维向量空间 `V` 上的线性变换，
则 (i)、(ii)、(iii)、(iv) 四条陈述两两等价。 -/
abbrev p6_1_stmt : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (n : ℕ) (T : V →ₗ[K] V),
    IsNDimEnd K V n T → p6_stmt K V n T

end

end awesome_exams.ma107.midterm.y2025_fall.p6
