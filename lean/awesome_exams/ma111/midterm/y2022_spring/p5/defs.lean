module

public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p5

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 5 题：定义

题面：设 `V` 是 `n` 维 `k`-向量空间，`f` 是 `V` 上的一个非退化双线性函数。证明：

- 5-1：任给 `V` 上的双线性函数 `φ`，存在 `V` 上唯一的一个线性变换 `A_φ`，使得
  `φ(u, v) = f(A_φ(u), v)` 对所有 `u, v ∈ V` 成立；
- 5-2：令 `σ = φ ↦ A_φ`，则 `σ` 是线性空间 `Bil(V)` 到 `Hom_k(V, V)` 的同构映射。

本文件抽取题面中的基本概念（`K` 为任意域，`V` 为 `K`-向量空间，双线性函数用
`LinearMap.BilinForm K V` 即 `V →ₗ[K] V →ₗ[K] K` 表示）：

- `IsNondegenerate f`：双线性函数 `f` 非退化，即左根与右根均为零；
- `IsAphi f φ A`：线性变换 `A : V →ₗ[K] V` 满足 `φ(u, v) = f(A u, v)` 对所有
  `u, v ∈ V` 成立，即 `A` 是题面中 `φ` 所对应的线性变换 `A_φ`。
-/

/-- 双线性函数 `f` 非退化：左根与右根均为零。即

- 左分离性：若 `∀ w, f v w = 0`，则 `v = 0`；
- 右分离性：若 `∀ v, f v w = 0`，则 `w = 0`。

在有限维向量空间上这两个条件等价；这里同时要求两者。该定义与 Mathlib 的
`LinearMap.BilinForm.Nondegenerate`（`SeparatingLeft f ∧ SeparatingRight f`）
一致，对应题面“非退化双线性函数”的通常含义（其 Gram 矩阵可逆、诱导的
`V → V*` 为单射）。 -/
def IsNondegenerate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : LinearMap.BilinForm K V) : Prop :=
  (∀ v : V, (∀ w : V, f v w = 0) → v = 0) ∧
    (∀ w : V, (∀ v : V, f v w = 0) → w = 0)

/-- 线性变换 `A : V →ₗ[K] V` 是双线性函数 `φ` 相对于 `f` 所对应的线性变换 `A_φ`：
对任意 `u, v ∈ V`，`f(A u, v) = φ(u, v)`（等价地，题面中的 `φ(u, v) = f(A u, v)`）。 -/
def IsAphi {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f φ : LinearMap.BilinForm K V) (A : Module.End K V) : Prop :=
  ∀ u v : V, f (A u) v = φ u v

end

end awesome_exams.ma111.midterm.y2022_spring.p5
