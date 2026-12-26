module

public import awesome_exams.ma103.final.y2024_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma103.final.y2024_spring.p1_4

open scoped Matrix

@[expose] public section

/-!
# MA103 2024 春 期末 1-4

题面：下列矩阵中哪一个不可对角化？
(A) $\begin{pmatrix} 0 & 0 & 0 \\ 1 & 0 & 0 \\ 0 & 2 & 1 \end{pmatrix}$
(B) $\begin{pmatrix} 1 & 2 & -1 \\ 2 & 0 & 0 \\ -1 & 0 & 0 \end{pmatrix}$
(C) $\begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 1 & 2 & -1 \end{pmatrix}$
(D) $\begin{pmatrix} 0 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 1 & 2 \end{pmatrix}$

正确选项为 (A)。矩阵 (A) 的特征多项式为 $t^2(t - 1)$，特征值 $0$ 的代数重数为 $2$，
但特征空间 $N(A)$ 只有一维（由 $(0, 1, -2)$ 张成），几何重数 $1 < 2$，故不可对角化。
(B) 为实对称矩阵，可对角化；(C) 的特征值为 $0, 0, -1$，特征值 $0$ 的特征空间维数为 $2$，
可对角化；(D) 为下三角矩阵，对角线元素 $0, 1, 2$ 互异，可对角化。
-/

/-- 1-4：选项 (A) 不可对角化，而选项 (B)、(C)、(D) 均可对角化。 -/
abbrev p1_4_stmt : Prop :=
  ¬ IsDiagonalizable matA ∧
    IsDiagonalizable matB ∧
    IsDiagonalizable matC ∧
    IsDiagonalizable matD

end

end awesome_exams.ma103.final.y2024_spring.p1_4
