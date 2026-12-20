module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.TypeStar
import Mathlib.CategoryTheory.Category.Init

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2021_fall.p1_e

open scoped Matrix

@[expose] public section

/-- 有限维内积空间上的正规算子：`T T† = T† T`。 -/
def IsNormalOperator {K E : Type*} [RCLike K] [NormedAddCommGroup E]
    [InnerProductSpace K E] [FiniteDimensional K E] (T : E →ₗ[K] E) : Prop :=
  T * T.adjoint = T.adjoint * T

/-- `ℝ²` 上逆时针旋转 `90°` 的线性算子，矩阵为
$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$。 -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)

end

end awesome_exams.ma103.final.y2021_fall.p1_e
