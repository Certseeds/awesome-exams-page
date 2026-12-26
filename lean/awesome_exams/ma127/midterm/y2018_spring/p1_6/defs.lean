module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.midterm.y2018_spring.p1_6

@[expose] public section

/-!
# MA127 2018 春 期中 判断题 1-6 的给定对象

题面断言：若 $f(x,y)$ 及 $f_x,f_y,f_{xy},f_{yx}$ 在包含 $(a,b)$ 的
某个开区域内都有定义，则 $f_{xy}(a,b)=f_{yx}(a,b)$。

反例取经典函数
$$f(x,y)=\begin{cases}
  \dfrac{xy(x^2-y^2)}{x^2+y^2},&(x,y)\ne(0,0),\\ 0,&(x,y)=(0,0).
\end{cases}$$
其四个一阶、二阶（混合）偏导在 $\mathbb R^2$ 上处处存在，但
$f_{xy}(0,0)=-1$、$f_{yx}(0,0)=1$（见 `f16` 与 `mixedXY`、`mixedYX`）。
-/

/-- 第 1-6 题的反例函数 $f(x,y)=\frac{xy(x^2-y^2)}{x^2+y^2}$
（$(x,y)\ne(0,0)$），$f(0,0)=0$。 -/
noncomputable def f16 (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else
    p.1 * p.2 * (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)

/-- 混合偏导 $f_{xy}(x,y)=\partial_y(\partial_x f)(x,y)$（先对 $x$ 后对 $y$）。 -/
noncomputable def mixedXY (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ => f (t, s)) x) y

/-- 混合偏导 $f_{yx}(x,y)=\partial_x(\partial_y f)(x,y)$（先对 $y$ 后对 $x$）。 -/
noncomputable def mixedYX (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => f (t, s)) y) x

/-- 函数 $f$ 在点 $(x,y)$ 处一阶偏导 $f_x,f_y$ 与混合偏导 $f_{xy},f_{yx}$
都存在（即相应切片函数及混合偏导函数在该点可微）。 -/
def HasAllPartialsAt (f : ℝ × ℝ → ℝ) (x y : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t : ℝ => f (t, y)) x ∧
  DifferentiableAt ℝ (fun s : ℝ => f (x, s)) y ∧
  DifferentiableAt ℝ (fun s : ℝ => deriv (fun t : ℝ => f (t, s)) x) y ∧
  DifferentiableAt ℝ (fun t : ℝ => deriv (fun s : ℝ => f (t, s)) y) x

end

end awesome_exams.ma127.midterm.y2018_spring.p1_6
