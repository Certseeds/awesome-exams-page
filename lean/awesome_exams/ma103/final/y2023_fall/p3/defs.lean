module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p3

open scoped Matrix

@[expose] public section

/-- 第 3 题给定的 $5 \times 5$ 矩阵 $A$。题面同时给出其特征多项式
$p(x) = -x^3(x-1)^2$ 与 $A-I$ 的行最简形；这两项数据（以及参考答案）只有将题面
矩阵第 5 行第 5 列取为 $-5$ 时才成立（题面排版为 $5$），故此处按 $A_{55}=-5$ 取矩阵。 -/
def matA : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3, 5, 8, 1, -6;
     -3, -4, -7, 1, 9;
     3, 4, 7, -1, -9;
     -3, -4, -7, 1, 9;
     2, 3, 5, 0, -5]

/-- 第 3-a 题答案中使 $S^{-1} A S$ 对角化的可逆矩阵 $S$。 -/
def matS : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 3, 7, 1, 3;
     -1, -2, -3, 1, 0;
     1, 0, 0, -1, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 0, 1]

/-- 对角矩阵 $\operatorname{diag}(0,0,0,1,1)$。 -/
def diagLambda : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal (![0, 0, 0, 1, 1] : Fin 5 → ℝ)

end

end awesome_exams.ma103.final.y2023_fall.p3
