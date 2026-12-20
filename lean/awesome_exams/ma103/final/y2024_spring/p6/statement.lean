module

public import awesome_exams.ma103.final.y2024_spring.p6.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p6

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 第 6 题

题面：考虑二次型
$$Q(x, y, z) = \lambda(x^2 + y^2 + z^2) + 2xy + 2xz - 2yz.$$
- 6-a：当 $\lambda$ 取何值时 $Q$ 正定？
- 6-b：当 $\lambda$ 取何值时 $Q$ 负定？
- 6-c：求方程
$3(x^2+y^2+z^2) + 2xy + 2xz - 2yz = 1$
所定义二次曲面的类型。

记 $M_\lambda = \lambda I + B$，其中
$B = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & -1 \\ 1 & -1 & 0 \end{pmatrix}$。
$B$ 的特征多项式为 $(t-1)^2(t+2)$，故 $M_\lambda$ 的特征值为
$\lambda + 1$（二重）与 $\lambda - 2$（一重）。
因此 $Q$ 正定当且仅当 $\lambda + 1 > 0$ 且 $\lambda - 2 > 0$，即 $\lambda > 2$；
$Q$ 负定当且仅当 $\lambda + 1 < 0$ 且 $\lambda - 2 < 0$，即 $\lambda < -1$。
当 $\lambda = 3$ 时特征值为 $4, 4, 1$，二次型正定，经正交变换可化为标准形
$4u^2 + 4v^2 + w^2$，方程 $4u^2 + 4v^2 + w^2 = 1$ 为椭球面。
-/

/-- 6-a：二次型 $Q_\lambda$ 正定当且仅当 $\lambda > 2$。 -/
abbrev p6_a_stmt : Prop :=
  ∀ lam : ℝ, IsPositiveDefinite (quadMat lam) ↔ 2 < lam

/-- 6-b：二次型 $Q_\lambda$ 负定当且仅当 $\lambda < -1$。 -/
abbrev p6_b_stmt : Prop :=
  ∀ lam : ℝ, IsNegativeDefinite (quadMat lam) ↔ lam < -1

/-- 6-c：当 $\lambda = 3$ 时二次型 $Q_3$ 正定，且存在正交矩阵 $Q$
使 $Q^{\top} M_3 Q = \operatorname{diag}(4, 4, 1)$，故方程
$Q_3(x,y,z) = 1$ 经正交变换化为标准形
$4u^2 + 4v^2 + w^2 = 1$，即椭球面。 -/
abbrev p6_c_stmt : Prop :=
  IsPositiveDefinite (quadMat 3) ∧
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Qᵀ * Q = 1 ∧ Qᵀ * quadMat 3 * Q = Matrix.diagonal ![4, 4, 1]

/-- 第 6 题总命题：6-a（正定条件）、6-b（负定条件）与 6-c（$\lambda=3$ 时椭球面）
的合取。 -/
abbrev p6_stmt : Prop :=
  p6_a_stmt ∧ p6_b_stmt ∧ p6_c_stmt

end

end awesome_exams.ma103.final.y2024_spring.p6
