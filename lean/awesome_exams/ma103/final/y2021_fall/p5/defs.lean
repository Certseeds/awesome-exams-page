module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p5

@[expose] public section

/-- 有限维内积空间上的正规算子：`T T† = T† T`。 -/
def IsNormalOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (T : E →ₗ[K] E) : Prop :=
  T * T.adjoint = T.adjoint * T

/-- 线性算子 `T` 是等距（保范）：`∀ x, ‖T x‖ = ‖x‖`。 -/
def IsIsometryOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] (T : E →ₗ[K] E) : Prop :=
  ∀ x : E, ‖T x‖ = ‖x‖

end

end awesome_exams.ma103.final.y2021_fall.p5
