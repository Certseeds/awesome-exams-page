module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p9

@[expose] public section

/-!
# MA117 2018 秋 期末 第九题（牛顿法）的给定对象

两条曲线 $y=x(1-x)$ 与 $y=2x-1$ 的交点满足
$$x(1-x)=2x-1\iff x^2+x-1=0.$$
牛顿法应用于 $f(x)=x^2+x-1$：
$$x_{n+1}=x_n-\frac{f(x_n)}{f'(x_n)}
  =x_n-\frac{x_n^2+x_n-1}{2x_n+1}.$$
初始值 $x_0=1$。
-/

/-- 第九题中的多项式 $f(x)=x^2+x-1$。 -/
noncomputable def poly (x : ℝ) : ℝ :=
  x ^ 2 + x - 1

/-- 牛顿迭代一步：$x\mapsto x-\dfrac{f(x)}{f'(x)}$。 -/
noncomputable def newtonStep (x : ℝ) : ℝ :=
  x - poly x / deriv poly x

/-- 初始近似 $x_0=1$。 -/
noncomputable def x0 : ℝ := 1

/-- 第一次迭代结果 $x_1=\mathrm{newtonStep}\,x_0$。 -/
noncomputable def x1 : ℝ := newtonStep x0

/-- 第二次迭代结果 $x_2=\mathrm{newtonStep}\,x_1$。 -/
noncomputable def x2 : ℝ := newtonStep x1

/-- 交点的正根 $r=\dfrac{\sqrt5-1}{2}$。 -/
noncomputable def r : ℝ :=
  (Real.sqrt 5 - 1) / 2

end

end awesome_exams.ma117.final.y2018_fall.p9
