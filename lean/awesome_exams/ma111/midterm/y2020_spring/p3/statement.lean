module

public import awesome_exams.ma111.midterm.y2020_spring.p3.defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option linter.style.header false

namespace awesome_exams.ma111.midterm.y2020_spring.p3

@[expose] public section

/-!
# 2020 春 高等代数 II 期中 第 3 题

题面：给定矩阵 $A$，求 $A$ 的 Jordan 标准形 $J$ 并给出可逆矩阵 $P$ 使 $P^{-1} A P = J$。

本文件把答案中给出的具体矩阵 `jordanJ` 与 `matP` 写入命题：
- `IsJordanForm jordanJ`：`jordanJ` 是 Jordan 标准形（`diag(1, J_2(-2))` 的形状）；
- `matP.det ≠ 0`：`matP` 可逆；
- `matA * matP = matP * jordanJ`：即 $P^{-1} A P = J$（`matP` 可逆时二者等价）。
-/

/-- 第 3 题：矩阵 `matA` 的 Jordan 标准形为 `jordanJ = diag(1, J_2(-2))`，且 `matP` 可逆
并满足 `matA * matP = matP * jordanJ`（等价于 `matP⁻¹ * matA * matP = jordanJ`）。 -/
abbrev p3_stmt : Prop :=
  IsJordanForm jordanJ ∧ matP.det ≠ 0 ∧ matA * matP = matP * jordanJ

end

end awesome_exams.ma111.midterm.y2020_spring.p3
