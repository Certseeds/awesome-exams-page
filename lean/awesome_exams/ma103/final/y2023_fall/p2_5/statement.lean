module

public import awesome_exams.ma103.final.y2023_fall.p2_5.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2023_fall.p2_5

open scoped Matrix

@[expose] public section

/-- 第 2-5 题：若非零实矩阵 $B$ 的每一列都是该齐次线性方程组的解
（即系数矩阵乘以 $B$ 为零矩阵），则必有 $a = 1$ 且 $|B| = \det B = 0$。 -/
abbrev p2_5_stmt : Prop :=
  ∀ (a : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
    B ≠ 0 → systemMatrix a * B = 0 → a = 1 ∧ B.det = 0

end

end awesome_exams.ma103.final.y2023_fall.p2_5
