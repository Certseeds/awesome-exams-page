module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p1_2

@[expose] public section

/-!
# MA127 2020 春 期末 1-2 的给定对象

原题面：若 $f(x,y)=\sin x+\sin y$，则对任意方向 $u$，$f(x,y)$ 的方向导数
满足 $-\sqrt2\le D_u f(x,y)\le\sqrt2$。

题面中的“方向”按通常约定取单位向量 $u=(u_1,u_2)$（$u_1^2+u_2^2=1$）。
-/

/-- 题设函数 $f(x,y)=\sin x+\sin y$。 -/
noncomputable def f1_2 (x y : ℝ) : ℝ :=
  Real.sin x + Real.sin y

/-- 函数 $f1_2$ 在点 $(x,y)$ 沿方向 $u=(u_1,u_2)$ 的方向导数：
$\left.\frac{d}{dt}\right|_{t=0} f(x+t u_1,\ y+t u_2)$。 -/
noncomputable def dirDeriv1_2 (x y u1 u2 : ℝ) : ℝ :=
  deriv (fun t : ℝ => f1_2 (x + t * u1) (y + t * u2)) 0

end

end awesome_exams.ma127.final.y2020_spring.p1_2
