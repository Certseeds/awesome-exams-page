module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2021_spring.p2_1

@[expose] public section

/-!
# MA127 2021 春 期中 填空题 2-1 的给定对象

题面向量 $\vec a,\vec b,\vec c$ 视为 `Fin 3 → ℝ`；
标准内积与单位向量条件为
$$\vec a\cdot\vec b=\sum_{i=0}^{2}a_i b_i,\qquad
  |\vec a|^2=\sum_{i=0}^{2}a_i^2=1.$$
因此“$\vec a,\vec b,\vec c$ 为单位向量”按每个向量分别写成
`IsUnitVec3 a`、`IsUnitVec3 b`、`IsUnitVec3 c`（注意并非逐分量平方和）。
-/

/-- $\mathbb R^3$ 向量（分量类型为 `Fin 3 → ℝ`）的标准内积。 -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- $\mathbb R^3$ 向量 $u$ 是单位向量：$\sum_i u_i^2=1$。 -/
def IsUnitVec3 (u : Fin 3 → ℝ) : Prop :=
  ∑ i : Fin 3, (u i) ^ 2 = 1

end

end awesome_exams.ma127.midterm.y2021_spring.p2_1
