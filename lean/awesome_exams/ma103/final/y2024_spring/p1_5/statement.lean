module

public import awesome_exams.ma103.final.y2024_spring.p1_5.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_5

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-5

题面：设 $A$ 为 $3 \times 3$ 置换矩阵，则 $\det(-(A^{\top})^{2024})$ 等于 ( )
(A) $0$；(B) $2024$；(C) $1$；(D) $-1$。

正确选项为 (D)。置换矩阵满足 $\det A = \pm 1$，故
$\det((A^{\top})^{2024}) = (\det A)^{2024} = 1$；又对 $3 \times 3$ 矩阵
$\det(-M) = (-1)^3 \det M = -\det M$，因此结果为 $-1$。
-/

/-- 1-5：对任意 $3 \times 3$ 置换矩阵 $A$，
$\det(-(A^{\top})^{2024}) = -1$。 -/
abbrev p1_5_stmt : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsPermutationMatrix A →
    Matrix.det (-((Aᵀ) ^ 2024)) = -1

end

end awesome_exams.ma103.final.y2024_spring.p1_5
