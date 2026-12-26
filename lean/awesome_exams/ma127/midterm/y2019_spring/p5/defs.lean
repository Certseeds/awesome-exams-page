module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p5

@[expose] public section

/-!
# MA127 2019 春 期中 第五题（星形线弧长与旋转曲面面积）的给定对象

曲线参数化为
$$x=\cos^3 t,\qquad y=\sin^3 t,\qquad 0\le t\le\frac\pi2.$$
其导数为
$$\frac{dx}{dt}=-3\cos^2t\sin t,\qquad
  \frac{dy}{dt}=3\sin^2t\cos t,$$
速率为
$$\sqrt{\left(\frac{dx}{dt}\right)^2+\left(\frac{dy}{dt}\right)^2}
  =3\sin t\cos t\quad\left(0\le t\le\frac\pi2\right).$$
-/

/-- 星形线的 $x$ 坐标 $x(t)=\cos^3t$。 -/
noncomputable def x5 (t : ℝ) : ℝ :=
  (Real.cos t) ^ 3

/-- 星形线的 $y$ 坐标 $y(t)=\sin^3t$。 -/
noncomputable def y5 (t : ℝ) : ℝ :=
  (Real.sin t) ^ 3

/-- 星形线的 $x$ 导数 $dx/dt=-3\cos^2t\sin t$。 -/
noncomputable def dx5 (t : ℝ) : ℝ :=
  -3 * (Real.cos t) ^ 2 * Real.sin t

/-- 星形线的 $y$ 导数 $dy/dt=3\sin^2t\cos t$。 -/
noncomputable def dy5 (t : ℝ) : ℝ :=
  3 * (Real.sin t) ^ 2 * Real.cos t

/-- 星形线的速率
$\sqrt{(dx/dt)^2+(dy/dt)^2}$。 -/
noncomputable def speed5 (t : ℝ) : ℝ :=
  Real.sqrt ((dx5 t) ^ 2 + (dy5 t) ^ 2)

end

end awesome_exams.ma127.midterm.y2019_spring.p5
