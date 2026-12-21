module

public import awesome_exams.ma127.final.y2020_spring_2.p9.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p9

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）9（解答题）

原题面：求由曲面 $z=\sqrt r$（上方）、柱面 $r=4$（侧面）和 $xy$ 平面
（下方）围成的立体的重心。

计算：在柱坐标下
$$V=\int_0^{2\pi}\!\int_0^4\!\int_0^{\sqrt r}r\,dz\,dr\,d\theta
=2\pi\int_0^4 r^{3/2}\,dr=\frac{128\pi}{5}>0,$$
$$\iiint_\Omega z\,dV
=\int_0^{2\pi}\!\int_0^4\!\int_0^{\sqrt r} zr\,dz\,dr\,d\theta
=2\pi\int_0^4\frac{r^2}{2}\,dr=\frac{64\pi}{3}.$$
由关于 $z$ 轴的旋转对称性 $\iiint_\Omega x\,dV=\iiint_\Omega y\,dV=0$，故
$$\bar x=0,\quad \bar y=0,\quad
\bar z=\frac{64\pi/3}{128\pi/5}=\frac56.$$

重心为 $(0,0,\frac56)$。本命题断言立体体积为正且重心坐标等于此三元组。
-/

/-- 第 9 题：立体体积为正且重心为 $(0,0,\frac56)$。 -/
abbrev p9_stmt : Prop :=
  0 < volume9 ∧ centroid9 = ((0 : ℝ), (0 : ℝ), (5 : ℝ) / 6)

end

end awesome_exams.ma127.final.y2020_spring_2.p9
