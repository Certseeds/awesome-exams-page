module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_1

@[expose] public section

/-!
# MA127 2019 春 期中 选择题 2-1 的给定对象

题面向量 $\vec a,\vec b$ 视为 `Fin 3 → ℝ`；标准内积与长度平方为
$$\vec a\cdot\vec b=\sum_{i=0}^{2}a_i b_i,\qquad
  |\vec a|^2=\sum_{i=0}^{2}a_i^2.$$
选项 (C) 断言 $|\vec a+\vec b|=|\vec a-\vec b|$，平方后即
$\sum_i(a_i+b_i)^2=\sum_i(a_i-b_i)^2$，由正交性
$\vec a\cdot\vec b=0$ 直接成立。
-/

/-- $\mathbb R^3$ 向量（分量类型为 `Fin 3 → ℝ`）的标准内积。 -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- $\mathbb R^3$ 向量的欧氏长度平方 $\sum_i u_i^2$。 -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (u i) ^ 2

end

end awesome_exams.ma127.midterm.y2019_spring.p2_1
