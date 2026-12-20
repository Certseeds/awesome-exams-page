module

public import awesome_exams.ma103.final.y2021_fall.p3.defs
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p3

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 3 题

设 `V` 是有限维内积空间，`T ∈ ℒ(V)` 正规，`U ≤ V` 为 `T`-不变子空间。
求证 `U^⊥` 也是 `T`-不变子空间。

本文件在全域 `RCLike 𝕜`（包含 `ℝ` 与 `ℂ`）上叙述；有限维性保证正交分解与标准证明适用。
-/

/-- 第 3 题：正规算子的不变子空间的正交补仍是不变子空间。 -/
abbrev p3_stmt : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E),
    IsNormalOperator T →
    ∀ U : Submodule 𝕜 E,
      IsInvariantSubspace T U → IsInvariantSubspace T (Submodule.orthogonal U)

end

end awesome_exams.ma103.final.y2021_fall.p3
