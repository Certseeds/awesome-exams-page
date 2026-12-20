module

public import awesome_exams.ma103.final.y2023_fall.p3.defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p3

open scoped Matrix

@[expose] public section

/-- 第 3-a 题：给出的 $S$ 可逆（行列式为单位），且 $S^{-1} A S =
\operatorname{diag}(0,0,0,1,1)$，即 $S$ 将 $A$ 对角化。 -/
abbrev p3_a_stmt : Prop :=
  IsUnit matS.det ∧ matS⁻¹ * matA * matS = diagLambda

/-- 第 3-b 题：对任意正整数 $k$，有 $A^k = A$。 -/
abbrev p3_b_stmt : Prop :=
  ∀ k : ℕ, 0 < k → matA ^ k = matA

/-- 第 3 题总命题：`3-a` 与 `3-b` 的合取。 -/
abbrev p3_stmt : Prop :=
  p3_a_stmt ∧ p3_b_stmt

end

end awesome_exams.ma103.final.y2023_fall.p3
