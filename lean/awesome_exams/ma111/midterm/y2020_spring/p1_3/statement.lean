module

public import awesome_exams.ma111.midterm.y2020_spring.p1_3.defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_3

@[expose] public section

/-- 第 1 题 (1-3)：设 `K` 是任意域，`V` 是 6 维 `K`-向量空间（`Module.finrank K V = 6`），
`N : Module.End K V` 是循环的幂零变换（`IsCyclicNilpotent N`）。则 `0` 作为 `N` 的特征值，
其几何重数为 `1`。这里 `0` 的特征子空间是 `LinearMap.ker N`（特征值 `0` 对应的特征子空间为
`ker (N - 0 • 1) = ker N`），故几何重数编码为 `Module.finrank K (LinearMap.ker N) = 1`。 -/
abbrev p1_3_stmt : Prop :=
  ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V],
    Module.finrank K V = 6 → ∀ (N : Module.End K V),
      IsCyclicNilpotent N → Module.finrank K (LinearMap.ker N) = 1

end

end awesome_exams.ma111.midterm.y2020_spring.p1_3
