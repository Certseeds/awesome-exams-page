module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p4

open scoped Matrix

@[expose] public section

/-- 第 4 题的 $7 \times 7$ 三对角矩阵：主对角线为 $5$，上次对角线为 $3$，
下次对角线为 $2$，其余元素为 $0$。 -/
def matA : Matrix (Fin 7) (Fin 7) ℝ :=
  !![5, 3, 0, 0, 0, 0, 0;
     2, 5, 3, 0, 0, 0, 0;
     0, 2, 5, 3, 0, 0, 0;
     0, 0, 2, 5, 3, 0, 0;
     0, 0, 0, 2, 5, 3, 0;
     0, 0, 0, 0, 2, 5, 3;
     0, 0, 0, 0, 0, 2, 5]

end

end awesome_exams.ma103.final.y2024_spring.p4
