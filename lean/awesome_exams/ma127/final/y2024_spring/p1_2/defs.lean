module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p1_2

@[expose] public section

/-!
# MA127 2024 春 期末 选择题 1-2 的给定对象

题面给出的二元函数
$$f(x,y)=\arctan\frac{x}{y}$$
在点 $(0,1)$ 处求梯度。该点附近 $y>0$，故 $x/y$ 有定义且
$f$ 光滑；偏导数用一元切片求导定义，梯度按
$\nabla f=(f_x,f_y)$ 定义。
-/

/-- 题设函数 $f(x,y)=\arctan(x/y)$。 -/
noncomputable def f12 (p : ℝ × ℝ) : ℝ :=
  Real.arctan (p.1 / p.2)

/-- 偏导数 $f_x(p)$（第一变元切片求导）。 -/
noncomputable def partialX12 (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f12 (x, p.2)) p.1

/-- 偏导数 $f_y(p)$（第二变元切片求导）。 -/
noncomputable def partialY12 (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f12 (p.1, y)) p.2

/-- 梯度 $\nabla f(x,y)=(f_x(x,y),f_y(x,y))$。 -/
noncomputable def grad12 (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialX12 p, partialY12 p)

end

end awesome_exams.ma127.final.y2024_spring.p1_2
