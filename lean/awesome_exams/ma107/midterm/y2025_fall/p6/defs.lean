module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p6

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 6 题：基本定义

第 6 题讨论域 `K` 上 `n` 维向量空间 `V` 上的线性变换 `T`。
在 Lean 中，“`V` 上的线性变换”取为线性映射 `T : V →ₗ[K] V`（即 `Module.End K V`
的元素）；`IsNDimEnd K V n T` 形式化共同前提“`T` 是 `n` 维空间 `V` 上的线性变换”
（线性性由 `T` 的类型 `V →ₗ[K] V` 给出，谓词本体断言 `V` 有限维且 `dim_K V = n`）；
`IsBasisFamily K V` 形式化“`v₁, …, vₙ` 是 `V` 的一组基”。
-/

/-- 第 6 题共同前提：`T` 是域 `K` 上 `n` 维有限维向量空间 `V` 上的线性变换。
`T : V →ₗ[K] V` 已由类型保证是线性变换，本谓词断言其所在空间 `V` 是 `n` 维的，
即 `V` 有限维且 `dim_K V = n`。 -/
def IsNDimEnd (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    (n : ℕ) (_T : V →ₗ[K] V) : Prop :=
  FiniteDimensional K V ∧ Module.finrank K V = n

/-- 向量族 `v : Fin n → V`（即 `v₁, …, vₙ`）是 `V` 的一组基：`v` 线性无关且张成 `V`。 -/
def IsBasisFamily (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    {n : ℕ} (v : Fin n → V) : Prop :=
  LinearIndependent K v ∧ Submodule.span K (Set.range v) = ⊤

end

end awesome_exams.ma107.midterm.y2025_fall.p6
