module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_4

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-4 的给定对象

题面：若函数 $y=y(x)$ 的参数方程为
$$x=2t+\ln^2 t,\qquad y=(t+\ln t)^2,\qquad t>0,$$
则 $\left.\frac{d^2y}{dx^2}\right|_{t=1}=$ $\underline{\quad\quad\quad}$。

按参数方程求导公式，$\frac{dy}{dx}=\frac{y'(t)}{x'(t)}$（在 $x'(t)\ne0$ 处），
$\frac{d^2y}{dx^2}=\frac{\frac{d}{dt}(y'(t)/x'(t))}{x'(t)}$。
`dyDx24`、`d2yDx224` 按此定义；虽然定义在全实轴上使用实数除法，
在 $t=1$ 附近 $x'(t)>0$ 不为零，故局部等同于题设 $t>0$ 上的参数求导。
-/

/-- 参数方程中的 $x(t)=2t+\ln^2 t$。 -/
noncomputable def x24 (t : ℝ) : ℝ :=
  2 * t + (Real.log t) ^ 2

/-- 参数方程中的 $y(t)=(t+\ln t)^2$。 -/
noncomputable def y24 (t : ℝ) : ℝ :=
  (t + Real.log t) ^ 2

/-- 一阶导数 $\dfrac{dy}{dx}=\dfrac{y'(t)}{x'(t)}$。 -/
noncomputable def dyDx24 (t : ℝ) : ℝ :=
  deriv y24 t / deriv x24 t

/-- 二阶导数
$\dfrac{d^2y}{dx^2}
 =\dfrac{\frac{d}{dt}(y'(t)/x'(t))}{x'(t)}$。 -/
noncomputable def d2yDx224 (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => dyDx24 s) t / deriv x24 t

end

end awesome_exams.ma127.final.y2023_spring.p2_4
