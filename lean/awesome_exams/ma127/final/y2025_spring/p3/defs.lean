module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p3

@[expose] public section

/-!
# MA127 2025 春 期末 第三题的给定对象

题面：曲线 $C$ 由参数方程 $x=t-\sin t,\ y=1-\cos t$ 定义。
(1) 求 $C$ 在 $t=\pi/3$ 对应点处的切线方程；
(2) 求 $\frac{d^2y}{dx^2}$。

按参数方程求导公式，`dyDx3 t` 为 $\frac{y'(t)}{x'(t)}$，
`d2yDx23 t` 为 $\frac{\frac{d}{dt}(dy/dx)}{x'(t)}$；
`tangentLine3 t` 为过参数点且斜率为 `dyDx3 t` 的直线。
方程在 $x'(t)=1-\cos t\ne0$ 时即通常的切线；
$t=2k\pi$ 为摆线尖点，命题 (2) 仅在非尖点处陈述。
-/

/-- 参数方程的 $x(t)=t-\sin t$。 -/
noncomputable def x3 (t : ℝ) : ℝ :=
  t - Real.sin t

/-- 参数方程的 $y(t)=1-\cos t$。 -/
noncomputable def y3 (t : ℝ) : ℝ :=
  1 - Real.cos t

/-- 参数曲线的点 $(x(t),y(t))$。 -/
noncomputable def curve3 (t : ℝ) : ℝ × ℝ :=
  (x3 t, y3 t)

/-- 一阶导数 $\dfrac{dy}{dx}=\dfrac{y'(t)}{x'(t)}$。 -/
noncomputable def dyDx3 (t : ℝ) : ℝ :=
  deriv y3 t / deriv x3 t

/-- 二阶导数
$\dfrac{d^2y}{dx^2}
 =\dfrac{\frac{d}{dt}(y'(t)/x'(t))}{x'(t)}$。 -/
noncomputable def d2yDx23 (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => dyDx3 s) t / deriv x3 t

/-- 曲线在参数 $t$ 处的切线（过 $C(t)$、斜率为 $dy/dx$ 的直线）。 -/
noncomputable def tangentLine3 (t : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.2 - y3 t = dyDx3 t * (q.1 - x3 t)}

end

end awesome_exams.ma127.final.y2025_spring.p3
