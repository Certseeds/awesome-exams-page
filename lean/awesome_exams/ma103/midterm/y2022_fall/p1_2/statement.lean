module

public import awesome_exams.ma103.midterm.y2022_fall.p1_2.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p1_2

@[expose] public section

/-!
# 2022 秋 线性代数 期中 选择题 1-(2)

题面：下列哪个矩阵可以写成初等矩阵的乘积？

正确选项为 (B)。在域上，一个方阵是有限个初等矩阵的乘积，当且仅当它是可逆方阵
（高斯消元/矩阵求逆基本定理），又等价于行列式非零。
- (A) `matA` 是 `2 × 3` 非方阵，而初等矩阵均为方阵，方阵乘积必为方阵，故不可能。
- (B) `matB` 行列式为 `-2 ≠ 0`，可逆，故为初等矩阵乘积。
- (C) `matC` 第 1、2 行相同，行列式为 `0`，不可逆。
- (D) `matD` 行列式按第一行展开为 `-3 * 4 - 2 * 1 + 7 * 2 = -12 - 2 + 14 = 0`，不可逆。
-/

/-- 1-(2) 题（正确选项 B）：矩阵 B 的行列式非零（可逆，从而是初等矩阵的乘积），
而方阵 C、D 的行列式均为零（不可逆）。 -/
abbrev p1_2_stmt : Prop :=
  matB.det ≠ 0 ∧ matC.det = 0 ∧ matD.det = 0

end

end awesome_exams.ma103.midterm.y2022_fall.p1_2
