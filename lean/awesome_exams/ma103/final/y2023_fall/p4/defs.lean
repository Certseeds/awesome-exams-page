module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p4

open scoped Matrix

@[expose] public section

/-- 第 4 题给定的 $3 \times 3$ 实矩阵 $A$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 1, 0, 1; 0, 1, 1]

/-- 第 4 题 $Q R$ 分解中的正交矩阵 $Q$（答案给出的 Gram-Schmidt 结果）。 -/
noncomputable def matQ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 6, -1 / Real.sqrt 3;
     1 / Real.sqrt 2, -1 / Real.sqrt 6, 1 / Real.sqrt 3;
     0, 2 / Real.sqrt 6, 1 / Real.sqrt 3]

/-- 实方阵 $R$ 为上三角矩阵：主对角线下方元素全为零。 -/
def IsUpperTriangular {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, j < i → R i j = 0

end

end awesome_exams.ma103.final.y2023_fall.p4
