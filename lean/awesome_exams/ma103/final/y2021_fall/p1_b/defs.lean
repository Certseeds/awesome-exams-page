module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_b

@[expose] public section

/-- `U` 是线性算子 `T` 的不变子空间，即 `∀ x ∈ U, T x ∈ U`。 -/
def IsInvariantSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, T x ∈ U

end

end awesome_exams.ma103.final.y2021_fall.p1_b
