module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_2

open scoped Matrix

@[expose] public section

/-- 第 2-2 题给定的 $3 \times 2$ 实矩阵 $A$。 -/
def matA : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, -2; -1, 1; 2, 1]

/-- 实矩阵 $A$ 的奇异值 $s$（按标准刻画）：$s \ge 0$ 且 $s^2$ 是 $A^{\top} A$ 的特征值
（存在非零实向量 $v$ 使 $A^{\top} A v = s^2 v$）。 -/
def IsSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVec (Aᵀ * A) v = (s ^ 2) • v

end

end awesome_exams.ma103.final.y2023_fall.p2_2
