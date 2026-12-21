module

public import awesome_exams.ma127.final.y2019_spring.p6.defs
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p6

@[expose] public section

/-!
# MA127 2019 春 期末 第 6 题

原题面：设长方体内接于椭球
$\dfrac{x^2}{a^2}+\dfrac{y^2}{b^2}+\dfrac{z^2}{c^2}=1$，
用拉格朗日乘数法求使其体积最大的长方体长、宽、高。

建模约定（重要）：
- 取长方体中心在原点、各棱平行于坐标轴，半棱长为 $x,y,z>0$；
  长、宽、高分别为 $2x,2y,2z$，体积 $V=8xyz$；
  “内接于椭球”即 $x^2/a^2+y^2/b^2+z^2/c^2\le1$；
- 题面与答案默认 $a,b,c>0$（椭球非退化），命题中也显式假设。

结论：对 $a,b,c>0$，最大体积为 $\dfrac{8abc}{3\sqrt3}$，
等号当且仅当 $x=a/\sqrt3,\ y=b/\sqrt3,\ z=c/\sqrt3$，
此时长、宽、高为 $\dfrac{2a}{\sqrt3},\dfrac{2b}{\sqrt3},
\dfrac{2c}{\sqrt3}$。

形式化约定：
- 命题首先断言最优点半棱长 $(a/\sqrt3,b/\sqrt3,c/\sqrt3)$ 满足椭球约束
  `BoxInsideEllipsoid6 a b c (a / Real.sqrt 3) (b / Real.sqrt 3) (c / Real.sqrt 3)`；
- 进一步以长、宽、高 $L,W,H$ 刻画：当半棱长 $(L/2,W/2,H/2)$ 满足
  `BoxInsideEllipsoid6 a b c (L / 2) (W / 2) (H / 2)`（即 $L,W,H>0$ 且顶点位于椭球内）时，
  体积 $LWH\le 8abc/(3\sqrt3)$，且等号当且仅当
  $L=2a/\sqrt3,\ W=2b/\sqrt3,\ H=2c/\sqrt3$。
-/

/-- 第 6 题：椭球内接长方体（轴对齐、中心在原点）的最优半棱长可行，且长宽高 $L,W,H$
满足椭球约束时最大体积为 $8abc/(3\sqrt3)$，等号当且仅当
$L=2a/\sqrt3,\ W=2b/\sqrt3,\ H=2c/\sqrt3$。 -/
abbrev p6_stmt : Prop :=
  ∀ a b c : ℝ,
    0 < a → 0 < b → 0 < c →
    BoxInsideEllipsoid6 a b c (a / Real.sqrt 3) (b / Real.sqrt 3) (c / Real.sqrt 3) ∧
    (∀ L W H : ℝ,
      BoxInsideEllipsoid6 a b c (L / 2) (W / 2) (H / 2) →
      L * W * H ≤ 8 * a * b * c / (3 * Real.sqrt 3) ∧
        (L * W * H = 8 * a * b * c / (3 * Real.sqrt 3) ↔
          L = 2 * a / Real.sqrt 3 ∧ W = 2 * b / Real.sqrt 3 ∧
            H = 2 * c / Real.sqrt 3))

end

end awesome_exams.ma127.final.y2019_spring.p6
