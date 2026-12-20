module

public import awesome_exams.ma103.final.y2021_fall.p5.defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p5

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 5 题

题面：设 `F = ℂ`，证明 `T` 是等距当且仅当 `T` 是正规算子且 `T` 的每个特征值 `λ`
都满足 `|λ| = 1`。

这里 `T` 为有限维复内积空间 `V` 上的线性算子，等距用保范条件 `‖T x‖ = ‖x‖` 表示，
特征值用 Mathlib 的 `Module.End.HasEigenvalue`，`|λ|` 用复数的范数 `‖λ‖`。
-/

/-- 第 5 题：复有限维内积空间上的算子 `T` 为等距，当且仅当 `T` 正规且其所有特征值
的模都为 `1`。 -/
abbrev p5_stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E),
    IsIsometryOperator T ↔
      IsNormalOperator T ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue T μ → ‖μ‖ = 1

end

end awesome_exams.ma103.final.y2021_fall.p5
