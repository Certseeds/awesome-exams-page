module

public import awesome_exams.ma111.midterm.y2020_spring.p1_1.defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_1

@[expose] public section

/-- 第 1 题 (1-1)：设 `N ∈ M_5(K)` 是幂零指数恰为 `3` 的幂零矩阵（即 `N ^ 3 = 0` 且
`N ^ 2 ≠ 0`），则 `N` 的最小多项式为 `X ^ 3`。在该语义下最小多项式唯一，故无须
列举其他可能答案。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (K : Type*) [Field K] (N : Matrix (Fin 5) (Fin 5) K),
    IsNilpotentOfOrderThree N → minpoly K N = Polynomial.X ^ 3

end

end awesome_exams.ma111.midterm.y2020_spring.p1_1
