module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_5

@[expose] public section

/-- 复向量空间 `V` 上的线性变换 `A : Module.End ℂ V` 可逆：`A` 是自同态环
`Module.End ℂ V`（即 `V →ₗ[ℂ] V`）中的单位，等价地存在线性变换
`B : Module.End ℂ V` 使得 `A * B = 1` 且 `B * A = 1`（其中乘法为线性变换的复合）。
在 `V` 有限维时，这与 `A` 作为映射是双射（`Function.Bijective A`）以及
`LinearMap.ker A = ⊥` 相互等价。 -/
def IsInvertible {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) : Prop :=
  IsUnit A

end

end awesome_exams.ma111.midterm.y2020_spring.p2_5
