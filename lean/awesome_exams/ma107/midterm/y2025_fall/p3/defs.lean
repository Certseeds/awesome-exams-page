module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Algebra.Basic

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p3

@[expose] public section

/-!
# 2025 秋 高等代数 I 期中 第 3 题：给定对象

仅保留题面直接给出的向量空间 $V = M_2(\mathbb{R})$、矩阵 $A$、有序向量组 $B$ 与线性变换
$T : V \to V,\ X \mapsto A X$，不预先在 `defs.lean` 中写死坐标反解公式。
-/

/-- 第 3 题中的向量空间 $V = M_2(\mathbb{R})$，即实数域上的全体 $2 \times 2$ 矩阵。 -/
abbrev V := Matrix (Fin 2) (Fin 2) ℝ

/-- 第 3 题给定的矩阵
$A = \begin{bmatrix} 1 & -3 \\ -1 & 5 \end{bmatrix}$。 -/
def matA : V :=
  !![1, -3; -1, 5]

/-- 第 3 题给定的有序基 $B = (b_1, b_2, b_3, b_4)$，其中
$b_1 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$、
$b_2 = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$、
$b_3 = \begin{bmatrix} 1 & 0 \\ 1 & 0 \end{bmatrix}$、
$b_4 = \begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$。 -/
def basisB : Fin 4 → V :=
  ![!![1, 0; 0, 0], !![1, 1; 0, 0], !![1, 0; 1, 0], !![0, 0; 0, 1]]

/-- 第 3 题给定的线性变换 $T : V \to_{\mathbb{R}} V,\ X \mapsto A X$。 -/
def T : V →ₗ[ℝ] V :=
  LinearMap.mulLeft ℝ matA

end

end awesome_exams.ma107.midterm.y2025_fall.p3
