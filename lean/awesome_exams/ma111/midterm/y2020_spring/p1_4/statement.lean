module

public import awesome_exams.ma111.midterm.y2020_spring.p1_4.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p1_4

@[expose] public section

/-- 第 1 题 (1-4)：实向量空间 $V = \mathbb{R}[X]_{\le 2}$ 上的双线性型
$\varphi(f, g) = \sum_{i=0}^{2} f'(i)\, g(i)$ 在有序基 $B = (1, X, X^2)$（`basisB`）下的
Gram 矩阵为
$\begin{pmatrix} 0 & 0 & 0 \\ 3 & 3 & 5 \\ 6 & 10 & 18 \end{pmatrix}$。 -/
abbrev p1_4_stmt : Prop :=
  gram = !![0, 0, 0; 3, 3, 5; 6, 10, 18]

end

end awesome_exams.ma111.midterm.y2020_spring.p1_4
