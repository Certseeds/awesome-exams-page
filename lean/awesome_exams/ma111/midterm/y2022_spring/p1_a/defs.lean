module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p1_a

@[expose] public section

/-- 线性变换 `Q` 是幂等变换：`Q ^ 2 = Q`。 -/
def IsIdempotentEnd {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (Q : Module.End K V) : Prop :=
  Q ^ 2 = Q

/-- 有限维线性变换 `Q` 可对角化：存在由 `Q` 的特征向量组成的基 `b`，
其特征值函数为 `d : Fin (finrank K V) → K`，即 `Q (b i) = d i • b i` 对所有 `i` 成立。 -/
def IsDiagonalizable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : Module.End K V) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (d : Fin (Module.finrank K V) → K),
    ∀ i, Q (b i) = d i • b i

end

end awesome_exams.ma111.midterm.y2022_spring.p1_a
