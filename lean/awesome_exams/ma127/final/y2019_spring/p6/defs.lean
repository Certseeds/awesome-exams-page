module

public import Mathlib.Basic.Real.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p6

@[expose] public section

/-!
# MA127 2019 春 期末 第 6 题（椭球内接长方体最大体积）

题面：在椭球
$$\frac{x^2}{a^2}+\frac{y^2}{b^2}+\frac{z^2}{c^2}=1$$
内放置一个长方体（取中心在原点、各棱平行于坐标轴的长方体，半棱长
分别为 $x,y,z>0$，则长、宽、高分别为 $2x,2y,2z$，体积为 $8xyz$；
由椭球对称性及旋转/平移不变性，此建模限制不改变最大体积与最优边长），
用拉格朗日乘数法求使其体积最大的长、宽、高。

约束为 $\dfrac{x^2}{a^2}+\dfrac{y^2}{b^2}+\dfrac{z^2}{c^2}=1$；
用 $u=\frac{x^2}{a^2},v=\frac{y^2}{b^2},w=\frac{z^2}{c^2}$ 的 AM-GM
可得最大体积 $\dfrac{8abc}{3\sqrt3}$，在
$$x=\frac a{\sqrt3},\qquad y=\frac b{\sqrt3},\qquad z=\frac c{\sqrt3}$$
处取到，即长、宽、高分别为
$\dfrac{2a}{\sqrt3},\dfrac{2b}{\sqrt3},\dfrac{2c}{\sqrt3}$。
-/

/-- 半棱长为 $x,y,z$ 的长方体体积 $8xyz$。 -/
def halfBoxVolume6 (x y z : ℝ) : ℝ :=
  8 * x * y * z

/-- 半棱长 $x,y,z>0$ 的长方体顶点 $(\pm x,\pm y,\pm z)$ 位于椭球内：
$x^2/a^2+y^2/b^2+z^2/c^2\le1$。 -/
def BoxInsideEllipsoid6 (a b c x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + z ^ 2 / c ^ 2 ≤ 1

end

end awesome_exams.ma127.final.y2019_spring.p6
