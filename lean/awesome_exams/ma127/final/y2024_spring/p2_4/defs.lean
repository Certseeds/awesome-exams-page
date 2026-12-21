module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_4

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-4 的给定对象

题面：设
$$f(x,y)=e^{\cos x^2}+x^3y^2+\ln\left(1+\sqrt{1+y^4}\right),$$
求 $f_{xy}$。这里 $\cos x^2$ 按通常约定解释为 $\cos(x^2)$；
即使按别的解释，该项仅为 $x$ 的函数，对 $y$ 求偏导后仍为零，
不影响结果。混合偏导 $f_{xy}$ 取为 $(f_x)_y$。
-/

/-- 题设函数
$f(x,y)=e^{\cos(x^2)}+x^3y^2+\ln(1+\sqrt{1+y^4})$。 -/
noncomputable def f24 (p : ℝ × ℝ) : ℝ :=
  Real.exp (Real.cos (p.1 ^ 2)) + p.1 ^ 3 * p.2 ^ 2 +
    Real.log (1 + Real.sqrt (1 + p.2 ^ 4))

/-- 偏导数 $f_x(p)$（第一变元切片求导）。 -/
noncomputable def partialX24 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x : ℝ => f (x, p.2)) p.1

/-- 偏导数 $f_y(p)$（第二变元切片求导）。 -/
noncomputable def partialY24 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => f (p.1, y)) p.2

/-- 混合偏导数 $f_{xy}(p)=(f_x)_y(p)$。 -/
noncomputable def partialXY24 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialY24 (partialX24 f) p

end

end awesome_exams.ma127.final.y2024_spring.p2_4
