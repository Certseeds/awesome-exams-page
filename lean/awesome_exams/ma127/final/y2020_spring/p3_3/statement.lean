module

public import awesome_exams.ma127.final.y2020_spring.p3_3.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p3_3

@[expose] public section

/-!
# MA127 2020 春 期末 3-3（填空题）

原题面：求过直线 $x=-1+2t,\ y=3+t,\ z=-t$，且平行于直线
$x=-2t,\ y=t,\ z=1-t$ 的平面方程。

答案：$y+z=3$。

计算：第一条直线过点 $(-1,3,0)$、方向 $(2,1,-1)$；第二条直线方向
$(-2,1,-1)$。平面法向量与两方向都垂直：
$$(2,1,-1)\times(-2,1,-1)=(0,4,4),$$
取 $(0,1,1)$。过点 $(-1,3,0)$ 的平面为 $(y-3)+(z-0)=0$，即 $y+z=3$。

形式化说明：命题断言满足题设条件的平面方程系数 $(A,B,C,D)$ 恰好是
$(0,1,1,3)$ 的非零常数倍，即方程唯一确定为 $y+z=3$。
-/

/-- 第 3-3 题：过给定直线且平行于给定直线的平面方程为 $y+z=3$
（等价地，其方程系数是 $(0,1,1,3)$ 的非零常数倍）。 -/
abbrev p3_3_stmt : Prop :=
  ∀ A B C D : ℝ,
    IsPlane3_3 A B C D ↔
      ∃ k : ℝ, k ≠ 0 ∧ A = 0 ∧ B = k ∧ C = k ∧ D = 3 * k

end

end awesome_exams.ma127.final.y2020_spring.p3_3
