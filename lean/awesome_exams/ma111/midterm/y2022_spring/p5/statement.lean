module

public import awesome_exams.ma111.midterm.y2022_spring.p5.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p5

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 5 题

题面：设 `V` 是 `n` 维 `k`-向量空间，`f` 是 `V` 上的一个非退化双线性函数。证明：

- 5-1：任给 `V` 上的双线性函数 `φ`，存在 `V` 上唯一的一个线性变换 `A_φ`，使得
  `φ(u, v) = f(A_φ(u), v)` 对所有 `u, v ∈ V` 成立；
- 5-2：令 `σ : φ ↦ A_φ`，则 `σ` 是线性空间 `Bil(V)` 到 `Hom_k(V, V)` 的同构映射。

形式化约定：`K` 为任意域，`V` 为任意有限维 `K`-向量空间（维数 `n = finrank K V`；
不要求 `0 < n`，`n = 0` 的退化情形命题同样成立）；`Bil(V)` 取为
`LinearMap.BilinForm K V`（即 `V →ₗ[K] V →ₗ[K] K`），`Hom_k(V, V)` 取为
`Module.End K V`（即 `V →ₗ[K] V`）。`A_φ` 由 `IsAphi f φ A` 刻画（见 `defs.lean`）。
5-2 中的“同构映射”指线性同构：`σ` 是 `K`-线性映射且为双射。
-/

/-- 第 5 题 (5-1)：设 `K` 为任意域、`V` 为任意有限维 `K`-向量空间，`f` 是 `V` 上的
非退化双线性函数。则对任意双线性函数 `φ`，存在唯一的线性变换 `A : V →ₗ[K] V`
使得 `f(A u, v) = φ(u, v)` 对所有 `u, v ∈ V` 成立。 -/
abbrev p5_1_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : LinearMap.BilinForm K V), IsNondegenerate f →
    ∀ φ : LinearMap.BilinForm K V, ∃! A : Module.End K V, IsAphi f φ A

/-- 第 5 题 (5-2)：在 5-1 的记号下，映射 `σ : φ ↦ A_φ` 是线性空间 `Bil(V)` 到
`Hom_k(V, V)` 的线性同构，即存在 `K`-线性映射
`σ : BilinForm K V →ₗ[K] Module.End K V`，使得对所有 `φ` 有 `σ φ = A_φ`
（由 `IsAphi f φ (σ φ)` 刻画，结合 5-1 的唯一性即 `σ φ` 就是唯一满足定义的 `A_φ`），
且 `σ` 为双射。 -/
abbrev p5_2_stmt.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : LinearMap.BilinForm K V), IsNondegenerate f →
    ∃ σ : LinearMap.BilinForm K V →ₗ[K] Module.End K V,
      (∀ φ, IsAphi f φ (σ φ)) ∧ Function.Bijective σ

/-- 第 5 题（证明题）：5-1 与 5-2 的合取（`K`、`V` 各自可取任意宇宙层级）。 -/
abbrev p5_stmt.{u, v} : Prop := p5_1_stmt.{u, v} ∧ p5_2_stmt.{u, v}

end

end awesome_exams.ma111.midterm.y2022_spring.p5
