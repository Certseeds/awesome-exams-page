module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_3

open scoped Matrix

@[expose] public section

/-- 矩阵 $A$ 满足多项式方程 $A^2 + 4A - 5I = 0$。 -/
def SatisfiesPoly (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A * A + (4 : ℝ) • A - (5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0

end

end awesome_exams.ma103.final.y2024_spring.p2_3
