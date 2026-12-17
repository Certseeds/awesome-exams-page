module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option linter.style.header false

namespace awesome_exams.ma111.final.y2024_spring.p2

open scoped Matrix

@[expose] public section

/-!
# 2024 春 高等代数 II 期末 第 2 题

本文件给出第 2 题两小问涉及的基本对象：
- 2-1：开矩形 $X = (-0.01, 2\pi) \times (-0.01, 2\pi)$ 及函数 $f(x,y) = \cos x \cos y$；
- 2-2：所有实 $2 \times 2$ 正交矩阵组成的类型、函数 $f(A) = \operatorname{tr}(A^2)$
  以及旋转矩阵 $J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$。
-/

/-- 第 2-1 题的开矩形定义域
$X := (-0.01, 2\pi) \times (-0.01, 2\pi)$，其中 $-0.01 = -1/100$。 -/
abbrev X21 : Type :=
  {p : ℝ × ℝ // -(1 / 100 : ℝ) < p.1 ∧ p.1 < 2 * Real.pi ∧
    -(1 / 100 : ℝ) < p.2 ∧ p.2 < 2 * Real.pi}

/-- 第 2-1 题给定的函数 $f(x, y) = (\cos x)(\cos y)$，定义在开矩形 `X21` 上。 -/
noncomputable def f21 (p : X21) : ℝ :=
  Real.cos p.1.1 * Real.cos p.1.2

/-- 第 2-2 题：所有实 $2 \times 2$ 正交矩阵组成的类型，即满足
$A^{\mathsf T} A = I$ 的实矩阵 `A`。 -/
abbrev O2 : Type :=
  {A : Matrix (Fin 2) (Fin 2) ℝ // Aᵀ * A = 1}

/-- 第 2-2 题给定的函数 $f(A) = \operatorname{tr}(A^2)$，定义在正交矩阵集 `O2` 上。 -/
def f22 (A : O2) : ℝ :=
  Matrix.trace (A.1 * A.1)

/-- 第 2-2 题中的旋转矩阵
$J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$，即逆时针旋转 $90^\circ$ 的矩阵
（满足 $J_2^2 = -I$）。 -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

end

end awesome_exams.ma111.final.y2024_spring.p2
