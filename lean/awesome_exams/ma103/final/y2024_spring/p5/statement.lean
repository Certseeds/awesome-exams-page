module

public import awesome_exams.ma103.final.y2024_spring.p5.defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p5

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 第 5 题

题面：设 $A = \begin{pmatrix} 1 & 1 \\ 2 & 3 \\ 4 & 5 \end{pmatrix}$，
$P = A(A^{\top} A)^{-1} A^{\top}$。
- 5-a：求 $P$ 的全部特征值及其相应的线性无关特征向量；
- 5-b：证明 $P$ 可对角化。

$A$ 的列向量 $v_1 = (1,2,4)^{\top}$、$v_2 = (1,3,5)^{\top}$ 线性无关，
故 $A^{\top} A$ 可逆，且 $P A = A$，即 $v_1, v_2$ 是 $P$ 属于特征值 $1$ 的特征向量。
又 $(A^{\top} A)^{-1} A^{\top} v_0 = 0$ 等价于 $A^{\top} v_0 = 0$；
取 $v_0 = (2, 1, -1)^{\top}$ 或 $(-2, -1, 1)^{\top}$，验证 $A^{\top} v_0 = 0$，
故 $P v_0 = 0$，$v_0$ 是 $P$ 属于特征值 $0$ 的特征向量。
$v_1, v_2, v_0$ 线性无关（相应矩阵行列式非零），它们构成 $\mathbb{R}^3$ 的一组基，
故 $P$ 的全部特征值为 $1$（二重）、$0$（一重），特征多项式为 $X(X-1)^2$，
且 $P$ 可对角化。
-/

/-- 5-a：投影矩阵 $P$ 的特征多项式为 $X(X - 1)^2$（全部特征值为 $1, 1, 0$），
且 `vec1`、`vec2` 是特征值 $1$ 的线性无关特征向量，`vec0` 是特征值 $0$ 的特征向量；
三者线性无关（`LinearIndependent ℝ ![vec1, vec2, vec0]`，构成 $\mathbb{R}^3$ 的一组基）。 -/
abbrev p5_a_stmt : Prop :=
  matP.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 1) ^ 2 ∧
    matP *ᵥ vec1 = (1 : ℝ) • vec1 ∧
    matP *ᵥ vec2 = (1 : ℝ) • vec2 ∧
    matP *ᵥ vec0 = (0 : ℝ) • vec0 ∧
    LinearIndependent ℝ ![vec1, vec2, vec0]

/-- 5-b：投影矩阵 $P$ 可对角化。 -/
abbrev p5_b_stmt : Prop :=
  IsDiagonalizable matP

/-- 第 5 题总命题：5-a（特征值与特征向量基）与 5-b（可对角化）的合取。 -/
abbrev p5_stmt : Prop :=
  p5_a_stmt ∧ p5_b_stmt

end

end awesome_exams.ma103.final.y2024_spring.p5
