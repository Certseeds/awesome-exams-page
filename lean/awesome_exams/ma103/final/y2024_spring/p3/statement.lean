module

public import awesome_exams.ma103.final.y2024_spring.p3.defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p3

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 第 3 题

题面：给定 $A = \begin{pmatrix} 4 & 2 & 2 \\ 2 & 4 & 2 \\ 2 & 2 & 4 \end{pmatrix}$。
- 3-a：求 $A$ 的全部特征值；
- 3-b：求正交矩阵 $Q$ 使 $Q^{-1} A Q$ 为对角矩阵；
- 3-c：对任意正整数 $k$ 计算 $A^k$。

注意 $A = 2I + 2J$，其中 $J$ 为全 $1$ 矩阵，$J$ 的特征值为 $3$（一重，特征向量 $(1,1,1)$）
与 $0$（二重，特征子空间 $x + y + z = 0$），故 $A$ 的特征值为 $8$（一重）与 $2$（二重）。
正交对角化可取列向量为
$q_1 = \frac{1}{\sqrt3}(1,1,1)$（对应 $8$）、
$q_2 = \frac{1}{\sqrt2}(1,-1,0)$、$q_3 = \frac{1}{\sqrt6}(1,1,-2)$（对应 $2$），
此时 $Q^{\top} A Q = \operatorname{diag}(8, 2, 2)$。
又由谱分解 $A = 2(I - \frac{1}{3} J) + 8 \cdot \frac{1}{3} J$，得
$A^k = 2^k I + \frac{8^k - 2^k}{3} J$（对一切 $k \ge 1$，实际对 $k \ge 0$ 也成立）。
-/

/-- 3-a：$A$ 的特征多项式为 $(X - 2)^2 (X - 8)$，即全部特征值为
$2$（代数重数 $2$）与 $8$（代数重数 $1$）。 -/
abbrev p3_a_stmt : Prop :=
  matA.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 8)

/-- 3-b：存在正交矩阵 $Q$（$Q^{\top} Q = I$）使 $Q^{\top} A Q = \operatorname{diag}(8, 2, 2)$。 -/
abbrev p3_b_stmt : Prop :=
  ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
    Qᵀ * Q = 1 ∧ Qᵀ * matA * Q = Matrix.diagonal ![8, 2, 2]

/-- 3-c：对任意正整数 $k \ge 1$，
$A^k = 2^k I + \dfrac{8^k - 2^k}{3} J$，其中 $J$ 为全 $1$ 矩阵。 -/
abbrev p3_c_stmt : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    matA ^ k =
      (2 : ℝ) ^ k • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (((8 : ℝ) ^ k - (2 : ℝ) ^ k) / 3) • matJ

/-- 第 3 题总命题：3-a（特征值）、3-b（正交对角化）与 3-c（幂公式）的合取。 -/
abbrev p3_stmt : Prop :=
  p3_a_stmt ∧ p3_b_stmt ∧ p3_c_stmt

end

end awesome_exams.ma103.final.y2024_spring.p3
