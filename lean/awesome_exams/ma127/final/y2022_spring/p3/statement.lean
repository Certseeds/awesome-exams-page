module

public import awesome_exams.ma127.final.y2022_spring.p3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p3

@[expose] public section

/-!
# MA127 2022 春 期末 第三题

题面：求过原点且平行于直线 $l_1,l_2$ 的平面方程，其中
$l_1=\{x=1,\ y=-1+t,\ z=2+t\}$，
$l_2=\{x=-1+t,\ y=-2+2t,\ z=1+t\}$。

两直线方向向量 $\mathbf v_1=(0,1,1)$、$\mathbf v_2=(1,2,1)$，
法向量可取
$\mathbf v_1\times\mathbf v_2=(-1,1,-1)$，
故过原点的平面为 $-x+y-z=0$（或 $x-y+z=0$，方程相差非零常数倍）。
命题断言 $(-1,1,-1)$ 确为法向量，且任何非零法向量都与它成比例，
从而平面方程在非零常数倍意义下唯一。
-/

/-- 第三题：过原点且平行于 $l_1,l_2$ 的平面方程 $ax+by+cz+d=0$ 恰为 $d=0$ 且 $(a,b,c)=k(-1,1,-1)$（$k\ne0$）。 -/
abbrev p3_stmt : Prop :=
  ∀ a b c d : ℝ,
    IsTargetPlane3 a b c d ↔
      d = 0 ∧ ∃ k : ℝ, k ≠ 0 ∧ a = -k ∧ b = k ∧ c = -k

end

end awesome_exams.ma127.final.y2022_spring.p3
