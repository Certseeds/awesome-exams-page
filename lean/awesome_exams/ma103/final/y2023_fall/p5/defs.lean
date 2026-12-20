module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p5

open scoped Matrix

@[expose] public section

/-- 实数 $r$ 的平方根倒数 $\frac{1}{\sqrt r}$ 作为复数。 -/
noncomputable def invSqrtC (r : ℝ) : ℂ :=
  ((1 / Real.sqrt r : ℝ) : ℂ)

/-- 第 5 题给定的 $3 \times 3$ 复矩阵 $A$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 1, Complex.I; 0, -Complex.I, 0]

/-- 特征值 $0$ 对应的特征向量 $(1,0,-1)$。 -/
def evec0 : Fin 3 → ℂ :=
  ![1, 0, -1]

/-- 特征值 $-1$ 对应的特征向量 $(1,-i,1)$。 -/
def evecNeg1 : Fin 3 → ℂ :=
  ![1, -Complex.I, 1]

/-- 特征值 $2$ 对应的特征向量 $(1,2i,1)$。 -/
def evec2 : Fin 3 → ℂ :=
  ![1, 2 * Complex.I, 1]

/-- 第 5-c 题答案中的酉矩阵 $U$（列为归一化特征向量）。 -/
noncomputable def matU : Matrix (Fin 3) (Fin 3) ℂ :=
  !![invSqrtC 2, invSqrtC 3, invSqrtC 6;
     0, -Complex.I * invSqrtC 3, 2 * Complex.I * invSqrtC 6;
     -invSqrtC 2, invSqrtC 3, invSqrtC 6]

/-- 对角矩阵 $\operatorname{diag}(0,-1,2)$。 -/
def diagEigen : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (![0, -1, 2] : Fin 3 → ℂ)

end

end awesome_exams.ma103.final.y2023_fall.p5
