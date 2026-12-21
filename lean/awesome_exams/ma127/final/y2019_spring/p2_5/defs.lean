module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p2_5

@[expose] public section

/-!
# MA127 2019 春 期末 选择题 2-5 的给定对象

对二元函数 $f:\mathbb R^2\to\mathbb R$，记其在一点的偏导数为全微分
`fderiv ℝ f p` 沿坐标方向的值：
$$\partial_x f(p)=Df(p)(1,0),\qquad \partial_y f(p)=Df(p)(0,1).$$
-/

/-- 函数 $f$ 在点 $p$ 处对 $x$ 的偏导数 $\partial f/\partial x$。 -/
noncomputable def partialX2_5 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p ((1 : ℝ), (0 : ℝ))

/-- 函数 $f$ 在点 $p$ 处对 $y$ 的偏导数 $\partial f/\partial y$。 -/
noncomputable def partialY2_5 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p ((0 : ℝ), (1 : ℝ))

end

end awesome_exams.ma127.final.y2019_spring.p2_5
