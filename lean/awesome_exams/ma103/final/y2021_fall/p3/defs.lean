module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p3

@[expose] public section

/-- `U` 是线性算子 `T` 的不变子空间。 -/
def IsInvariantSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, T x ∈ U

/-- 有限维内积空间上的正规算子：`T T† = T† T`。 -/
def IsNormalOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (T : E →ₗ[K] E) : Prop :=
  T * T.adjoint = T.adjoint * T

end

end awesome_exams.ma103.final.y2021_fall.p3
