module

public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p7

@[expose] public section

/-- `f : V → V` 是刚性运动（保距映射），即 `∀ x y, ‖f x - f y‖ = ‖x - y‖`。 -/
def IsRigidMotion {E : Type*} [NormedAddCommGroup E] (f : E → E) : Prop :=
  ∀ x y : E, ‖f x - f y‖ = ‖x - y‖

/-- `g : V → V` 是平移，即存在 `v₀ ∈ V` 使 `g(v) = v + v₀` 对所有 `v` 成立。 -/
def IsTranslation {E : Type*} [AddCommGroup E] (g : E → E) : Prop :=
  ∃ v₀ : E, ∀ v : E, g v = v + v₀

end

end awesome_exams.ma103.final.y2021_fall.p7
