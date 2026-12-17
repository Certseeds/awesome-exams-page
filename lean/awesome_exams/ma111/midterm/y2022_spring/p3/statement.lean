module

public import awesome_exams.ma111.midterm.y2022_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2022_spring.p3

@[expose] public section

/-!
# 2022 春 高等代数 II 期中 第 3 题

题面：求矩阵
$A = \begin{pmatrix} 0 & 1 & 0 \\ -4 & 4 & 0 \\ -2 & 1 & 2 \end{pmatrix}$
的 Jordan 标准形（不用计算转移矩阵）。

参考答案：$\chi_A(\lambda) = (\lambda - 2)^3$，$\operatorname{rank}(A - 2I) = 1$，
$(A - 2I)^2 = 0$ 且 $A - 2I \ne 0$，故最小多项式为 $(\lambda - 2)^2$，
Jordan 标准形为 $J_2(2) \oplus J_1(2)$（块次序可换），例如
$J = \begin{pmatrix} 2 & 1 & 0 \\ 0 & 2 & 0 \\ 0 & 0 & 2 \end{pmatrix}$。

`defs.lean` 中的 `jordan` 本身就是 Jordan 标准形（分块对角
`diag(J_2(2), J_1(2))`）。本文件断言：`matA` 与 `jordan` 相似
（`AreSimilar matA jordan`，即存在可逆复矩阵 `P` 使 `P⁻¹ * matA * P = jordan`）。
由于 Jordan 标准形在相似意义下唯一且 `jordan` 已处于 Jordan 标准形，该断言等价于
“`matA` 的 Jordan 标准形为 `jordan = J_2(2) ⊕ J_1(2)`”（块次序可换）。
-/

/-- 第 3 题（计算题）：题面给定矩阵 `matA` 的 Jordan 标准形为
`jordan = J_2(2) ⊕ J_1(2)`；等价地，`matA` 与 `jordan` 相似
（存在可逆复矩阵 `P` 使 `P⁻¹ * matA * P = jordan`）。 -/
abbrev p3_stmt : Prop :=
  AreSimilar matA jordan

end

end awesome_exams.ma111.midterm.y2022_spring.p3
