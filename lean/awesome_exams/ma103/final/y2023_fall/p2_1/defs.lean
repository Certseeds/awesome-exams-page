module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_1

open scoped Matrix

@[expose] public section

/-- 列向量 $u$ 的自内积 $u^{\top} u = \sum_i u_i^2$。 -/
def dotSelf {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i, u i * u i

/-- 第 2-1 题给定的 $n \times n$ 矩阵 $A = I + u u^{\top}$，其中 $u$ 为实列向量。 -/
def matA {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + Matrix.vecMulVec u u

/-- 实数 $a$ 作为矩阵 $A$ 的特征值的代数重数，即其作为特征多项式根的重数。 -/
noncomputable def algMult {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) : ℕ :=
  Polynomial.rootMultiplicity a A.charpoly

end

end awesome_exams.ma103.final.y2023_fall.p2_1
