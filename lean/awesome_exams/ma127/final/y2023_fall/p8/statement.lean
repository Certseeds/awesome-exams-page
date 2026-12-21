module

public import awesome_exams.ma127.final.y2023_fall.p8.defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_fall.p8

@[expose] public section

/-!
# MA127 2023 秋 期末 第八题

题面：求由曲面
$$S_1=\{(x,y,z):x^2+y^2+4z^2=9,\ z\ge0\},\qquad
  S_2=\{(x,y,z):z=\sqrt{x^2+y^2}\}$$
围成的立体的体积。

独立核算：两曲面交线满足 $x^2+y^2=z^2$ 且 $x^2+y^2+4z^2=9$，
故 $5z^2=9$，$z=3/\sqrt5$（$z\ge0$），交圆半径为 $3/\sqrt5$。
在高度 $z$ 处，椭球内部截面圆半径为 $\sqrt{9-4z^2}$，
圆锥内部要求半径不超过 $z$。二者相等当且仅当 $z=3/\sqrt5$；
$0\le z\le3/\sqrt5$ 时 $z\le\sqrt{9-4z^2}$，截面圆半径为 $z$；
$3/\sqrt5\le z\le3/2$ 时圆锥约束自动满足，截面圆半径为 $\sqrt{9-4z^2}$。
因此
$$\begin{aligned}
V&=\pi\int_0^{3/\sqrt5}z^2\,dz
  +\pi\int_{3/\sqrt5}^{3/2}(9-4z^2)\,dz\\
&=\pi\cdot\frac{9}{5\sqrt5}
  +\pi\left[9z-\frac43z^3\right]_{3/\sqrt5}^{3/2}\\
&=\pi\left(\frac{9}{5\sqrt5}
  +9-\frac{99}{5\sqrt5}\right)
 =\pi\left(9-\frac{18}{\sqrt5}\right).
\end{aligned}$$
-/

/-- 第八题：该立体体积为 $\pi\left(9-\dfrac{18}{\sqrt5}\right)$。 -/
abbrev p8_stmt : Prop :=
  volume8 = Real.pi * (9 - 18 / Real.sqrt 5)

end

end awesome_exams.ma127.final.y2023_fall.p8
