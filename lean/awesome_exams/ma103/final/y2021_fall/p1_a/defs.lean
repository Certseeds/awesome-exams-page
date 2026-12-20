module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_a

@[expose] public section

/-- 第 1-a 题中的正算子：采用 Mathlib 的 `LinearMap.IsPositive`，即对称且
`∀ x, 0 ≤ re ⟪T x, x⟫`（在复情形下等价于自伴且 `⟪T x, x⟫` 为非负实数）。 -/
def IsPositiveOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) : Prop :=
  LinearMap.IsPositive T

end

end awesome_exams.ma103.final.y2021_fall.p1_a
