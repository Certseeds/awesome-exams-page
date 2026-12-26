module

public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2019_spring.p1_5

@[expose] public section

/-!
# MA127 2019 春 期中 判断题 1-5 的给定对象

题面比较单位圆与抛物线 $y=x^2$ 在原点处的曲率。

对平面正则曲线 $r=(x,y)$，曲率公式为
$$\kappa=\frac{|x'y''-y'x''|}{(x'^2+y'^2)^{3/2}}.$$
- 单位圆参数化 $r(t)=(\cos t,\sin t)$，在 $t=0$ 处
  $r'=(0,1)$、$r''=(-1,0)$，故 $\kappa=1$；
- 抛物线参数化 $r(t)=(t,t^2)$，在 $t=0$ 处
  $r'=(1,0)$、$r''=(0,2)$，故 $\kappa=2$。

因此 $1<2$，原断言“单位圆曲率大于抛物线在原点曲率”为**错**。
-/

/-- 平面二维向量的行列式（有向面积）$u_0v_1-u_1v_0$。 -/
noncomputable def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- 由速度向量 $u=r'$ 与加速度向量 $a=r''$ 给出的平面曲线曲率
$\kappa=\dfrac{|\det(r',r'')|}{\|r'\|^3}$。 -/
noncomputable def curvature2 (u a : Fin 2 → ℝ) : ℝ :=
  |det2 u a| / (Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2)) ^ 3

/-- 单位圆 $r(t)=(\cos t,\sin t)$ 的位置向量。 -/
noncomputable def circlePos5 (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos t, Real.sin t]

/-- 单位圆的速度向量 $r'(t)=(-\sin t,\cos t)$。 -/
noncomputable def circleVel5 (t : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin t, Real.cos t]

/-- 单位圆的加速度向量 $r''(t)=(-\cos t,-\sin t)$。 -/
noncomputable def circleAcc5 (t : ℝ) : Fin 2 → ℝ :=
  ![-Real.cos t, -Real.sin t]

/-- 抛物线 $y=x^2$ 的位置向量 $r(t)=(t,t^2)$。 -/
noncomputable def parabPos5 (t : ℝ) : Fin 2 → ℝ :=
  ![t, t ^ 2]

/-- 抛物线的速度向量 $r'(t)=(1,2t)$。 -/
noncomputable def parabVel5 (t : ℝ) : Fin 2 → ℝ :=
  ![1, 2 * t]

/-- 抛物线的加速度向量 $r''(t)=(0,2)$（常向量）。 -/
noncomputable def parabAcc5 (_t : ℝ) : Fin 2 → ℝ :=
  ![0, 2]

/-- 单位圆在 $t=0$ 处的曲率（值为 $1$）。 -/
noncomputable def curvCircle5 : ℝ :=
  curvature2 (circleVel5 0) (circleAcc5 0)

/-- 抛物线 $y=x^2$ 在原点（$t=0$）处的曲率（值为 $2$）。 -/
noncomputable def curvParab5 : ℝ :=
  curvature2 (parabVel5 0) (parabAcc5 0)

end

end awesome_exams.ma127.midterm.y2019_spring.p1_5
