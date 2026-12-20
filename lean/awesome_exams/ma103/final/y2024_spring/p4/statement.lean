module

public import awesome_exams.ma103.final.y2024_spring.p4.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p4

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 第 4 题

题面：求 $7 \times 7$ 三对角矩阵
$$A = \begin{pmatrix}
5 & 3 & 0 & 0 & 0 & 0 & 0 \\
2 & 5 & 3 & 0 & 0 & 0 & 0 \\
0 & 2 & 5 & 3 & 0 & 0 & 0 \\
0 & 0 & 2 & 5 & 3 & 0 & 0 \\
0 & 0 & 0 & 2 & 5 & 3 & 0 \\
0 & 0 & 0 & 0 & 2 & 5 & 3 \\
0 & 0 & 0 & 0 & 0 & 2 & 5
\end{pmatrix}$$
的行列式。

设 $D_n$ 为此类 $n$ 阶三对角矩阵的行列式，按第一行展开得递推
$$D_n = 5 D_{n-1} - 6 D_{n-2}, \qquad D_0 = 1,\ D_1 = 5.$$
特征方程 $r^2 - 5r + 6 = 0$ 的根为 $2, 3$，解得
$D_n = 3^{n+1} - 2^{n+1}$。故
$D_7 = 3^8 - 2^8 = 6561 - 256 = 6305$。
-/

/-- 第 4 题：该 $7 \times 7$ 三对角矩阵的行列式为 $6305$。 -/
abbrev p4_stmt : Prop :=
  matA.det = 6305

end

end awesome_exams.ma103.final.y2024_spring.p4
