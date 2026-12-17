module

public import awesome_exams.ma111.midterm.y2022_spring.p1_a.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_a

@[expose] public section

/-- 第 1 题 (1-A)（判断题）：设 `K` 为任意域、`V` 为任意有限维 `K`-向量空间，
`Q` 为 `V` 上的幂等线性变换（即 `Q ^ 2 = Q`），则 `Q` 可对角化，即存在由 `Q` 的
特征向量组成的基。 -/
abbrev p1_a_stmt : Prop :=
  ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : Module.End K V), IsIdempotentEnd Q → IsDiagonalizable Q

end

end awesome_exams.ma111.midterm.y2022_spring.p1_a
