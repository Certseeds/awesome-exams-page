module

public import awesome_exams.ma111.midterm.y2020_spring.p2_1.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_1

@[expose] public section

/-- 第 2 题 (2-1)：设 `V` 是有限维复向量空间，`A ∈ End(V)`。对于任意 `c ∈ ℂ`，
`A` 对应于特征值 `μ` 的广义特征子空间也是 `A + c • 1` 对应于特征值 `μ + c` 的广义特征子空间；
事实上两者的全广义特征子空间相同（特征值整体平移 `c`）。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (c μ : ℂ),
    fullGenEigenspace A μ = fullGenEigenspace (A + c • (1 : Module.End ℂ V)) (μ + c)

end

end awesome_exams.ma111.midterm.y2020_spring.p2_1
