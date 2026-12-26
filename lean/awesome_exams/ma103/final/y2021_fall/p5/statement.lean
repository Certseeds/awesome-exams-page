module

public import awesome_exams.ma103.final.y2021_fall.p5.defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p5

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 5 题

题面：设 `F = ℂ`，证明 `T` 是等距当且仅当 `T` 是正规算子且 `T` 的每个特征值 `λ`
都满足 `|λ| = 1`。

分两种情形给出两个结论：
1. 在有限维复内积空间 `V` 上，充要命题成立（`p5_stmt`）。
2. 若不限定有限维，在无限维复 Hilbert 空间 `ℓ²(ℕ, ℂ)` 上命题不成立：单侧右移算子
   `rightShift` 是等距算子，但不是正规算子，且没有任何特征值（`p5_infinite_stmt`）。
-/

/-- 第 5 题：复有限维内积空间上的算子 `T` 为等距，当且仅当 `T` 正规且其所有特征值
的模都为 `1`。 -/
abbrev p5_stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E),
    IsIsometryOperator T ↔
      IsNormalOperator T ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue T μ → ‖μ‖ = 1

/-- 第 5 题补充命题（无限维复 Hilbert 空间反例）：若不限定有限维，原充要命题不成立。
在无限维复 Hilbert 空间 `ℓ²(ℕ, ℂ)` 上，单侧右移算子 `rightShift` 是等距算子，
但不是正规算子（且没有任何特征值），从而“等距 ⇒ 正规”在无限维下为假。 -/
abbrev p5_infinite_stmt : Prop :=
  ¬ FiniteDimensional ℂ l2Seq ∧
    IsIsometryOperator rightShift.toLinearMap ∧
    ¬ IsNormalContinuousOperator rightShift ∧
    ∀ μ : ℂ, ¬ Module.End.HasEigenvalue rightShift.toLinearMap μ

end

end awesome_exams.ma103.final.y2021_fall.p5
