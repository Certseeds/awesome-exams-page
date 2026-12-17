module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import awesome_exams.ma111.midterm.y2020_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p2_4

@[expose] public section

/-- 第 2 题 (2-4)（判断题，答案“对”）：设 `A`、`B` 是 `3 × 3` 复矩阵，
若 `A`、`B` 具有相同的特征多项式 `A.charpoly = B.charpoly`，且具有相同的最小多项式
`minpoly ℂ A = minpoly ℂ B`（把矩阵视为 `ℂ`-代数 `Matrix (Fin 3) (Fin 3) ℂ` 中的元素），
则 `A`、`B` 在 `ℂ` 上相似（`AreSimilar A B`）。 -/
abbrev p2_4_stmt : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℂ,
    A.charpoly = B.charpoly → minpoly ℂ A = minpoly ℂ B → AreSimilar A B

end

end awesome_exams.ma111.midterm.y2020_spring.p2_4
