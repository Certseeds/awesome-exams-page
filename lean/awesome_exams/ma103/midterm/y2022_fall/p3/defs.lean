module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma103.midterm.y2022_fall.p3

@[expose] public section

/-!
# 第三大题（音响信号与噪声线性方程组）公共定义

传递系数矩阵 `H` 采用标准线性模型约定：矩阵的**行对应麦克风** M1、M2、M3，
**列对应声源**（扬声器 `S₁`、扬声器 `S₂`、噪声 `n`），
读数向量 `m = Matrix.mulVec H [s1, s2, n]ᵀ`。
题图中把 `S₁` 到 M1/M2/M3 标为 `h11/h12/h13`，
若按 `h_{ij}` 行列转置解释会使三个方程矛盾无解，属于题图下标笔误；
按行对应麦克风的解释方程组相容且有唯一解 `s₂ = 20, n = 10`。

为避免有限小数二进制的精度问题，矩阵元素全部写成精确分数，对应关系为：
`0.875 = 7/8`，`0.5 = 1/2`，`0.75 = 3/4`，
`0.25 = 1/4`，`0.625 = 5/8`，`0.375 = 3/8`。
-/

/-- 传递系数矩阵 `H`（行对应麦克风，列对应 `s₁, s₂, n`）。 -/
noncomputable def matH : Matrix (Fin 3) (Fin 3) ℝ :=
  !![7/8, 1/2, 3/4; 1/4, 1/2, 1/2; 5/8, 3/8, 1/2]

end

end awesome_exams.ma103.midterm.y2022_fall.p3
