module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_3

@[expose] public section

/-!
# MA127 2020 春 期末 3-3 的给定对象

原题面：求过直线 $x=-1+2t,\ y=3+t,\ z=-t$，且平行于直线
$x=-2t,\ y=t,\ z=1-t$ 的平面方程。

设平面方程为 $Ax+By+Cz=D$（$(A,B,C)\ne(0,0,0)$）。
- 过第一条直线等价于对一切 $t\in\mathbb R$ 有
  $A(-1+2t)+B(3+t)+C(-t)=D$；
- 平行于第二条直线等价于平面法向量 $(A,B,C)$ 与第二条直线的方向向量
  $(-2,1,-1)$ 垂直，即 $-2A+B-C=0$。
-/

/-- 平面 $Ax+By+Cz=D$ 过直线 $x=-1+2t,\ y=3+t,\ z=-t$，
且平行于方向向量为 $(-2,1,-1)$ 的直线。 -/
def IsPlane3_3 (A B C D : ℝ) : Prop :=
  (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
    (∀ t : ℝ, A * (-1 + 2 * t) + B * (3 + t) + C * (-t) = D) ∧
    -2 * A + B - C = 0

end

end awesome_exams.ma127.final.y2020_spring.p3_3
