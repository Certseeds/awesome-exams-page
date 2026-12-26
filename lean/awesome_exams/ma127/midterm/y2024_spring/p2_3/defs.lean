module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p2_3

@[expose] public section

/-!
# MA127 2024 春 期中 填空题 2-3 的给定对象

原题面：如果 $x=t^3+4t,\ y=t^2-3t$，那么
$\left.\dfrac{d^2y}{dx^2}\right|_{t=0}=\underline{\quad\quad\quad}$。

记 $x(t)=t^3+4t,\ y(t)=t^2-3t$。由
$$\frac{dy}{dx}=\frac{y'(t)}{x'(t)}=\frac{2t-3}{3t^2+4},$$
$$\frac{d^2y}{dx^2}
 =\frac{1}{x'(t)}\frac{d}{dt}\left(\frac{y'(t)}{x'(t)}\right)
 =\frac{-6t^2+18t+8}{(3t^2+4)^3},$$
代入 $t=0$ 得 $\dfrac{8}{64}=\dfrac18$。
-/

/-- 第 2-3 题参数方程中的 $x(t)=t^3+4t$。 -/
def x23 (t : ℝ) : ℝ := t ^ 3 + 4 * t

/-- 第 2-3 题参数方程中的 $y(t)=t^2-3t$。 -/
def y23 (t : ℝ) : ℝ := t ^ 2 - 3 * t

/-- 一阶导数 $\dfrac{dy}{dx}=\dfrac{y'(t)}{x'(t)}$（作为 $t$ 的函数）。 -/
noncomputable def dydx23 (t : ℝ) : ℝ :=
  deriv y23 t / deriv x23 t

/-- 二阶导数
$\dfrac{d^2y}{dx^2}
  =\dfrac{1}{x'(t)}\dfrac{d}{dt}\left(\dfrac{y'(t)}{x'(t)}\right)$
（作为 $t$ 的函数）。 -/
noncomputable def d2y23 (t : ℝ) : ℝ :=
  deriv dydx23 t / deriv x23 t

end

end awesome_exams.ma127.midterm.y2024_spring.p2_3
