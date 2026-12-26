module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_2

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-2 的给定对象

题面向量 $\vec a=\langle1,2,1\rangle$、
$\vec b=\langle-1,1,1\rangle$，所求 $\vec c$ 满足 $\vec c\perp\vec a$、
$\vec c\perp\vec b$ 且与第三个向量的点积为 $16$。

**原题面笔误**：题面第三个向量写作 $\langle i+2j+k\rangle=\langle1,2,1\rangle$，
恰与 $\vec a$ 相同；此时 $\vec c\perp\vec a$ 与
$\vec c\cdot\vec a=16$ 矛盾，无解。按答案应为
$\langle i-2j+k\rangle=\langle1,-2,1\rangle$（记作 `vecD`），
答案给出 $\vec c=(2,-4,6)$。
-/

/-- $\mathbb R^3$ 向量（分量类型为 `Fin 3 → ℝ`）的标准内积。 -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- 题面向量 $\vec a=\langle1,2,1\rangle$。 -/
def vecA : Fin 3 → ℝ :=
  ![1, 2, 1]

/-- 题面向量 $\vec b=\langle-1,1,1\rangle$。 -/
def vecB : Fin 3 → ℝ :=
  ![-1, 1, 1]

/-- 修正后的第三向量 $\langle1,-2,1\rangle=\vec i-2\vec j+\vec k$
（原题面误写作 $\vec i+2\vec j+\vec k$）。 -/
def vecD : Fin 3 → ℝ :=
  ![1, -2, 1]

/-- 第 2-2 题正确答案 $\vec c=(2,-4,6)$。 -/
def vecC : Fin 3 → ℝ :=
  ![2, -4, 6]

end

end awesome_exams.ma127.midterm.y2021_spring.p2_2
