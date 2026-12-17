module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_1

@[expose] public section

/-- `N ∈ M_5(K)` 是幂零指数恰为 `3` 的幂零矩阵：`N ^ 3 = 0` 且 `N ^ 2 ≠ 0`。 -/
def IsNilpotentOfOrderThree {K : Type*} [Field K] (N : Matrix (Fin 5) (Fin 5) K) : Prop :=
  N ^ 3 = 0 ∧ N ^ 2 ≠ 0

end

end awesome_exams.ma111.midterm.y2020_spring.p1_1
