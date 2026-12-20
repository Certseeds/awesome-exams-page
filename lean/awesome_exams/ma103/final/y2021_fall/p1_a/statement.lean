module

public import awesome_exams.ma103.final.y2021_fall.p1_a.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_a

@[expose] public section

/-!
# 2021 秋 线性代数 期末 第 1-a 题

题面：有限维复内积空间上两个正算子之和是正算子。

判断：真。两个正算子各自对称且 `⟪T x, x⟫ ≥ 0`，其和仍对称且
`⟪(S + T) x, x⟫ = ⟪S x, x⟫ + ⟪T x, x⟫ ≥ 0`。
-/

/-- 第 1-a 题：有限维复内积空间上两个正算子之和是正算子。 -/
abbrev p1_a_stmt : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S T : E →ₗ[ℂ] E),
    IsPositiveOperator S → IsPositiveOperator T → IsPositiveOperator (S + T)

end

end awesome_exams.ma103.final.y2021_fall.p1_a
