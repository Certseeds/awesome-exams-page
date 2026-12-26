module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p2_2

@[expose] public section

/-!
# MA127 2019 春 期中 选择题 2-2 的给定对象

题面两条直线
$$l_1:\ x=t,\ y=2t,\ z=-t,\qquad
  l_2:\ x=1-2t,\ y=t,\ z=-1+t.$$
其方向向量分别为 $v_1=(1,2,-1)$、$v_2=(-2,1,1)$；
$l_1$ 过原点，$l_2$ 过点 $(1,0,-1)$。
-/

/-- 直线 $l_1$ 上参数 $t$ 对应的点 $(t,2t,-t)$。 -/
noncomputable def l1 (t : ℝ) : Fin 3 → ℝ :=
  ![t, 2 * t, -t]

/-- 直线 $l_2$ 上参数 $t$ 对应的点 $(1-2t,t,-1+t)$。 -/
noncomputable def l2 (t : ℝ) : Fin 3 → ℝ :=
  ![1 - 2 * t, t, -1 + t]

/-- 直线 $l_1$ 的方向向量 $v_1=(1,2,-1)$。 -/
def dir1 : Fin 3 → ℝ :=
  ![1, 2, -1]

/-- 直线 $l_2$ 的方向向量 $v_2=(-2,1,1)$。 -/
def dir2 : Fin 3 → ℝ :=
  ![-2, 1, 1]

/-- $\mathbb R^3$ 中三个向量的混合积（行列式），用于判定共面性。 -/
noncomputable def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

end

end awesome_exams.ma127.midterm.y2019_spring.p2_2
