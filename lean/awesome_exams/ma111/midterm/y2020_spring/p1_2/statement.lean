module

public import awesome_exams.ma111.midterm.y2020_spring.p1_2.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_2

@[expose] public section

/-- 第 1 题 (1-2)：在任意域 `K` 上，取两个 `2 × 2` 矩阵
$A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$、
$B = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$（二者类型均为
`Matrix (Fin 2) (Fin 2) K`，故大小相同），
则 `A`、`B` 都是幂零矩阵，而 `A + B` 不是幂零矩阵。 -/
abbrev p1_2_stmt : Prop :=
  ∀ (K : Type*) [Field K],
    IsNilpotentMatrix (matA (K := K)) ∧
      IsNilpotentMatrix (matB (K := K)) ∧
        ¬ IsNilpotentMatrix (matA (K := K) + matB (K := K))

end

end awesome_exams.ma111.midterm.y2020_spring.p1_2
