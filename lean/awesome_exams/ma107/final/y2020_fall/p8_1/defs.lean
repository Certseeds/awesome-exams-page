module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma107.final.y2020_fall.p8_1

@[expose] public section

/-- `W` 是线性变换 `f` 的不变子空间：`f` 把 `W` 映入 `W`。 -/
def IsInvariant {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, f x ∈ W

end

end awesome_exams.ma107.final.y2020_fall.p8_1
