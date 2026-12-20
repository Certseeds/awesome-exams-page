module

public import awesome_exams.ma103.final.y2021_fall.p1_b.defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_b

universe u

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-b 题

题面：设 `V` 是 5 维向量空间，`T ∈ ℒ(V)`，则存在 `V` 的 4 维 `T`-不变子空间 `U`。

判断与数域说明：在课程标准的 `ℝ` 与 `ℂ` 语境下命题均为真（原题特选奇数维 5 与余维 1
不变子空间正是为了同时覆盖实数域 `ℝ`：奇数维实线性算子的对偶算子 `T'` 特征多项式为
5 次实多项式，必有实根，从而存在非零特征泛函，其核即 4 维 `T`-不变子空间；在 `ℂ` 上
同理）。故本命题同时陈述 `ℝ` 与 `ℂ` 两个数域上的结论。
-/

/-- 在指定基域 `K` 上：5 维向量空间上的任意线性算子存在 4 维不变子空间。 -/
abbrev p1_b_over (K : Type*) [Field K] : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = 5 →
    ∀ T : V →ₗ[K] V,
      ∃ U : Submodule K V, Module.finrank K U = 4 ∧ IsInvariantSubspace T U

/-- 第 1-b 题：在 `ℝ` 与 `ℂ` 上，5 维向量空间上的任意线性算子均存在 4 维不变子空间。 -/
abbrev p1_b_stmt : Prop :=
  p1_b_over.{u} ℝ ∧ p1_b_over.{u} ℂ

end

end awesome_exams.ma103.final.y2021_fall.p1_b
