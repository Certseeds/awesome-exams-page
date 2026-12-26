module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_4

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-4 的给定对象

题面向量函数 $r(t)$ 取值为 $\mathbb R^3$ 中的向量，这里用
`Fin 3 → ℝ` 表示；欧氏内积与长度平方分别为
$$\langle u,v\rangle=\sum_{i=0}^{2}u_i v_i,\qquad
  |u|^2=\sum_{i=0}^{2}u_i^2.$$
-/

/-- $\mathbb R^3$ 向量（分量类型为 `Fin 3 → ℝ`）的标准内积。 -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- $\mathbb R^3$ 向量的欧氏长度平方 $\sum_i u_i^2$。 -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (u i) ^ 2

end

end awesome_exams.ma127.midterm.y2019_spring.p1_4
