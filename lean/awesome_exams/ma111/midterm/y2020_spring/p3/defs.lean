module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Data.Sym.Sym2.Init

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p3

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 3 题：定义

本题给定矩阵 $A$，并给出答案中的矩阵 $J$（$A$ 的 Jordan 标准形）与可逆矩阵 $P$。
这里同时定义谓词 `IsJordanForm`，刻画 `3 × 3` 复矩阵的 Jordan 标准形：它是对角块分别为
`J_1`、`J_2`、`J_3` 型 Jordan 块的（块可任意排序的）分块对角矩阵。
-/

/-- 第 3 题给定的矩阵
$A = \begin{pmatrix} 4 & 6 & 0 \\ -3 & -5 & 0 \\ -3 & -6 & -2 \end{pmatrix}$。 -/
def matA : Matrix (Fin 3) (Fin 3) ℂ :=
  !![4, 6, 0; -3, -5, 0; -3, -6, -2]

/-- 答案中的矩阵 $J$：文档上它是 `A` 的 Jordan 标准形
$\operatorname{diag}(1, J_2(-2))$，其中 $J_2(-2)$ 是特征值 `-2` 的 `2` 阶 Jordan 块；
其 Jordan 标准形性质单独由 `IsJordanForm jordanJ` 断言。 -/
def jordanJ : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, -2, 1; 0, 0, -2]

/-- 答案中的可逆矩阵
$P = \begin{pmatrix} -2 & 0 & 1 \\ 1 & 0 & -1 \\ 0 & 3 & 0 \end{pmatrix}$，满足
$\det P = -3 \ne 0$ 与 $A P = P J$。 -/
def matP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-2, 0, 1; 1, 0, -1; 0, 3, 0]

/-- `3 × 3` 复矩阵 `J` 是 Jordan 标准形：`J` 可写成 `J_1`、`J_2`、`J_3` 型 Jordan 块的分块
对角矩阵（块的排列次序任意）。具体地，`J` 是下列四种形式之一：
- `diag(a, b, c)`（三个 `1` 阶块）；
- `diag(J_2(a), b)`（一个 `2` 阶块在前、一个 `1` 阶块在后）；
- `diag(a, J_2(b))`（一个 `1` 阶块在前、一个 `2` 阶块在后）；
- `J_3(a)`（一个 `3` 阶块）。

这四种形式穷尽了 `3 × 3` 矩阵的所有 Jordan 标准形：`3` 的分拆 `3`、`2 + 1`、`1 + 1 + 1`
分别对应第四、第二/第三、第一类；同一分拆下不同块次序给出相似的 Jordan 标准形。 -/
def IsJordanForm (J : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∃ a b c : ℂ, J = !![a, 0, 0; 0, b, 0; 0, 0, c]) ∨
    (∃ a b : ℂ, J = !![a, 1, 0; 0, a, 0; 0, 0, b]) ∨
    (∃ a b : ℂ, J = !![a, 0, 0; 0, b, 1; 0, 0, b]) ∨
    (∃ a : ℂ, J = !![a, 1, 0; 0, a, 1; 0, 0, a])

end

end awesome_exams.ma111.midterm.y2020_spring.p3
