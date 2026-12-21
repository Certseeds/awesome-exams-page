module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p1_2

@[expose] public section

/-!
# MA127 2019 春 期末 判断题 1-2 的给定对象

两平面分别为
$$x+y-2z=1,\qquad x+y+z=1,$$
其法向量为
$$\mathbf n_1=(1,1,-2),\qquad \mathbf n_2=(1,1,1).$$
两平面垂直当且仅当法向量正交：$\mathbf n_1\cdot\mathbf n_2=0$。
-/

/-- 平面 $x+y-2z=1$ 的法向量 $(1,1,-2)$。 -/
def normal1_2 : Fin 3 → ℝ := ![1, 1, -2]

/-- 平面 $x+y+z=1$ 的法向量 $(1,1,1)$。 -/
def normal2_2 : Fin 3 → ℝ := ![1, 1, 1]

/-- 两平面垂直：其法向量的欧氏点积为零。 -/
def PlanePerpendicular (n₁ n₂ : Fin 3 → ℝ) : Prop :=
  (∑ i : Fin 3, n₁ i * n₂ i) = 0

end

end awesome_exams.ma127.final.y2019_spring.p1_2
