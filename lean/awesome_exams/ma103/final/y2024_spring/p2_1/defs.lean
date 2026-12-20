module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_1

open scoped Matrix

@[expose] public section

/-- 题设中带参数的 $3 \times 3$ 实矩阵
$\begin{pmatrix} a & b & -3/7 \\ -3/7 & c & 2/7 \\ 2/7 & d & e \end{pmatrix}$。 -/
noncomputable def matA (a b c d e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, -(3 / 7 : ℝ); -(3 / 7 : ℝ), c, (2 / 7 : ℝ); (2 / 7 : ℝ), d, e]

/-- 谓词 `IsOrthogonal A`：$A$ 是正交矩阵，即 $A^{\top} A = I$。 -/
def IsOrthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Aᵀ * A = 1

end

end awesome_exams.ma103.final.y2024_spring.p2_1
