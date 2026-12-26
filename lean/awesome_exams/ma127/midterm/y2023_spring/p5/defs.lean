module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2023_spring.p5

@[expose] public section

/-!
# MA127 2023 春 期中 第五题（两直线共面与平面方程）的给定对象

题面两直线
$$L_1:\ x=t,\ y=1,\ z=1+t,\qquad
  L_2:\ x=1+2s,\ y=0,\ z=2s.$$
方位向量 $v_1=(1,0,1)$、$v_2=(2,0,2)=2v_1$ 平行，
两直线不同（$L_1$ 过 $A=(0,1,1)$，$L_2$ 过 $B=(1,0,0)$），
故存在唯一平面同时包含它们；由法向量
$v_1\times\overrightarrow{AB}=(1,2,-1)$
得过 $B$ 的平面 $x+2y-z=1$。
-/

/-- 第 5 题直线 $L_1$ 的参数方程 $(t,1,1+t)$。 -/
noncomputable def L1 (t : ℝ) : Fin 3 → ℝ :=
  ![t, 1, 1 + t]

/-- 第 5 题直线 $L_2$ 的参数方程 $(1+2s,0,2s)$。 -/
noncomputable def L2 (s : ℝ) : Fin 3 → ℝ :=
  ![1 + 2 * s, 0, 2 * s]

end

end awesome_exams.ma127.midterm.y2023_spring.p5
