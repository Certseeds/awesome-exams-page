module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2022_spring.p3

@[expose] public section

/-!
# MA127 2022 春 期末 第三题的给定对象

题面：求过原点且平行于两条直线
$$l_1=\{x=1,\ y=-1+t,\ z=2+t\},\qquad
  l_2=\{x=-1+t,\ y=-2+2t,\ z=1+t\}$$
的平面方程。

设一般平面方程为 $ax+by+cz+d=0$（法向 $(a,b,c)\ne(0,0,0)$）。
过原点等价于 $0\in\mathrm{Plane3}(a,b,c,d)$（即 $d=0$）；
两直线与平面平行（不相交）即对任意 $t\in\mathbb R$ 均有
$l_1(t)\notin\mathrm{Plane3}(a,b,c,d)$ 且 $l_2(t)\notin\mathrm{Plane3}(a,b,c,d)$。
-/

/-- $\mathbb R^3$ 中的点，坐标 `0,1,2` 对应 $(x,y,z)$。 -/
abbrev P3 := Fin 3 → ℝ

/-- 直线 $l_1(t)=(1,-1+t,2+t)$。 -/
def line1_3 (t : ℝ) : P3 :=
  ![1, -1 + t, 2 + t]

/-- 直线 $l_2(t)=(-1+t,-2+2t,1+t)$。 -/
def line2_3 (t : ℝ) : P3 :=
  ![-1 + t, -2 + 2 * t, 1 + t]

/-- 一般平面 $ax+by+cz+d=0$。 -/
def Plane3 (a b c d : ℝ) : Set P3 :=
  {p | a * p 0 + b * p 1 + c * p 2 + d = 0}

/-- 平面 $ax+by+cz+d=0$ 满足：法向非零、过原点，且两条直线均平行于该平面（与平面无交点）。 -/
def IsTargetPlane3 (a b c d : ℝ) : Prop :=
  ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
    (0 : P3) ∈ Plane3 a b c d ∧
      (∀ t : ℝ, line1_3 t ∉ Plane3 a b c d) ∧
        (∀ t : ℝ, line2_3 t ∉ Plane3 a b c d)

end

end awesome_exams.ma127.final.y2022_spring.p3
