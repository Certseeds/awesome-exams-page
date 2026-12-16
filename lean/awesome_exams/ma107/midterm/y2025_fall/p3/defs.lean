module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option linter.style.header false

namespace awesome_exams.ma107.midterm.y2025_fall.p3

@[expose] public section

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

/-- 第 3 题给定的线性映射 $T : V \to V,\ X \mapsto A X$。 -/
def T (X : V) : V :=
  matA * X

/-- 矩阵 $X = \begin{bmatrix} x & y \\ z & w \end{bmatrix}$ 在有序基
$B = (b_1, b_2, b_3, b_4)$ 下的坐标向量
$(c_1, c_2, c_3, c_4)^{\mathsf T} = (x - y - z,\ y,\ z,\ w)^{\mathsf T}$，
即满足 $X = c_1 b_1 + c_2 b_2 + c_3 b_3 + c_4 b_4$ 的唯一系数向量。 -/
def coordB (X : V) : Fin 4 → ℝ :=
  ![X 0 0 - X 0 1 - X 1 0, X 0 1, X 1 0, X 1 1]

/-- $T$ 在有序基 $B$ 下的矩阵表示 $T_B \in M_4(\mathbb{R})$，采用**列约定**：
其第 $j$ 列（$j = 1, 2, 3, 4$）为 $T(b_j)$ 在基 $B$ 下的坐标向量。
即 $(T_B)_{ij} = \bigl(\operatorname{coordB}(T(b_j))\bigr)_i$。 -/
def T_B : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => coordB (T (basisB j)) i

/-- $T$ 的核 $\operatorname{Ker}(T) = \{X \in V : T(X) = 0\}$。 -/
def kerT : Set V :=
  {X | T X = 0}

end

end awesome_exams.ma107.midterm.y2025_fall.p3
