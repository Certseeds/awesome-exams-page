module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_1

@[expose] public section

/-- 线性算子 `A` 对应于特征值 `μ` 的全广义特征子空间，
即 Mathlib 的 `A.genEigenspace μ ⊤`（所有 `ker (A - μ • 1) ^ k` 之并）。 -/
abbrev fullGenEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (μ : ℂ) : Submodule ℂ V :=
  A.genEigenspace μ ⊤

end

end awesome_exams.ma111.midterm.y2020_spring.p2_1
