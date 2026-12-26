module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2024_spring.p4

@[expose] public section

/-!
# MA127 2024 春 期中 第四题的给定对象

原题面：Find an equation for the circle of curvature of the graph of
$y=\cos x$ at $x=0$。

记 $f(x)=\cos x$。曲线 $y=f(x)$ 在 $x_0$ 处的曲率中心为
$$\left(x_0-\frac{f'(x_0)\bigl(1+f'(x_0)^2\bigr)}{f''(x_0)},\quad
  f(x_0)+\frac{1+f'(x_0)^2}{f''(x_0)}\right),$$
曲率半径为
$$R=\frac{\bigl(1+f'(x_0)^2\bigr)^{3/2}}{|f''(x_0)|}.$$
在 $x_0=0$ 处 $f(0)=1$、$f'(0)=0$、$f''(0)=-1$，故曲率中心为 $(0,0)$，
曲率半径为 $1$，曲率圆方程为 $x^2+y^2=1$。
-/

/-- 第 4 题函数 $y=\cos x$。 -/
noncomputable def y4 (x : ℝ) : ℝ := Real.cos x

/-- 曲线 $y=\cos x$ 在 $x_0$ 处的曲率中心横坐标
$x_0-\dfrac{f'(x_0)(1+f'(x_0)^2)}{f''(x_0)}$。 -/
noncomputable def centerX4 (x0 : ℝ) : ℝ :=
  x0 - deriv y4 x0 * (1 + deriv y4 x0 ^ 2) / iteratedDeriv 2 y4 x0

/-- 曲线 $y=\cos x$ 在 $x_0$ 处的曲率中心纵坐标
$f(x_0)+\dfrac{1+f'(x_0)^2}{f''(x_0)}$。 -/
noncomputable def centerY4 (x0 : ℝ) : ℝ :=
  y4 x0 + (1 + deriv y4 x0 ^ 2) / iteratedDeriv 2 y4 x0

/-- 曲线 $y=\cos x$ 在 $x_0$ 处的曲率半径
$\dfrac{(1+f'(x_0)^2)^{3/2}}{|f''(x_0)|}$。 -/
noncomputable def radius4 (x0 : ℝ) : ℝ :=
  (1 + deriv y4 x0 ^ 2) ^ ((3 : ℝ) / 2) / |iteratedDeriv 2 y4 x0|

end

end awesome_exams.ma127.midterm.y2024_spring.p4
