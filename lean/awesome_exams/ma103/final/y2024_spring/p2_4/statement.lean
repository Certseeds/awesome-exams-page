module

public import awesome_exams.ma103.final.y2024_spring.p2_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p2_4

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 2-4

题面：设
$$A = \begin{pmatrix} 1 & a & 1 \\ a & b & a \\ 1 & a & 1 \end{pmatrix}, \qquad
B = \begin{pmatrix} 2 & 0 & 0 \\ 0 & b & 0 \\ 0 & 0 & 0 \end{pmatrix},$$
且 $A$ 与 $B$ 相似，求 $a$。

$B$ 的特征多项式为 $t(t - 2)(t - b)$。对 $A$，注意到第一行与第三行相同，
$A$ 在向量 $(1, 0, -1)$ 上取值为 $0$，且子空间
$\operatorname{span}\{(1,0,1), (0,1,0)\}$ 不变，其限制矩阵为
$\begin{pmatrix} 2 & a \\ 2a & b \end{pmatrix}$。
故 $A$ 的特征多项式为
$$t\bigl(t^2 - (b + 2)t + (2b - 2a^2)\bigr).$$
相似矩阵特征多项式相同，与 $t(t - 2)(t - b) = t\bigl(t^2 - (b+2)t + 2b\bigr)$
比较一次项系数得 $2b - 2a^2 = 2b$，即 $a^2 = 0$，故 $a = 0$。
（当 $a = 0$ 时 $A$ 为实对称矩阵，特征值为 $0, 2, b$，确实与 $B$ 相似。）
-/

/-- 2-4：若 $A(a, b)$ 与 $\operatorname{diag}(2, b, 0)$ 相似，则 $a = 0$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ a b : ℝ, IsSimilar (matA a b) (matB b) → a = 0

end

end awesome_exams.ma103.final.y2024_spring.p2_4
