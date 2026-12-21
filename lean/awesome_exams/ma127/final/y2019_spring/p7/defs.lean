module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p7

@[expose] public section

/-!
# MA127 2019 春 期末 第 7 题（密切圆）的给定对象

抛物线 $y=x^2$ 在 $x=1$ 处的密切圆。
对可微函数 $f$ 的图像 $y=f(x)$：
- 曲率
  $$\kappa(x)=\frac{|f''(x)|}{\bigl(1+f'(x)^2\bigr)^{3/2}};$$
- 取凹侧单位法向量
  $$\mathbf n(x)=\frac{(-f'(x),\,1)}{\sqrt{1+f'(x)^2}};$$
- 密切圆圆心 $\mathbf c(x)=(x,f(x))+\dfrac{1}{\kappa(x)}\mathbf n(x)$，
  半径 $R(x)=\dfrac{1}{\kappa(x)}$。
其中导数用 `deriv` 表示；对 $f(x)=x^2$ 在 $x=1$ 处，
$\kappa(1)=\dfrac{2}{5\sqrt5}$，$R(1)=\dfrac{5\sqrt5}{2}$，
$\mathbf c(1)=(-4,\frac72)$，圆方程为
$(x+4)^2+(y-\frac72)^2=\frac{125}{4}$。
-/

/-- 抛物线 $y=x^2$ 的定义函数。 -/
def parabola7 (x : ℝ) : ℝ := x ^ 2

/-- 函数图像 $y=f(x)$ 在 $x$ 处的曲率
$\kappa(x)=|f''(x)|/(1+f'(x)^2)^{3/2}$。 -/
noncomputable def curvatureGraph7 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  |deriv (deriv f) x| / (Real.sqrt (1 + (deriv f x) ^ 2)) ^ 3

/-- 图像 $y=f(x)$ 在 $x$ 处指向凹侧的单位法向量
$(-f'(x),1)/\sqrt{1+f'(x)^2}$。 -/
noncomputable def unitNormalGraph7 (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (-deriv f x / Real.sqrt (1 + (deriv f x) ^ 2),
    1 / Real.sqrt (1 + (deriv f x) ^ 2))

/-- 图像 $y=f(x)$ 在 $x$ 处的密切圆圆心
$(x,f(x))+\dfrac{1}{\kappa(x)}\mathbf n(x)$。 -/
noncomputable def osculatingCenter7 (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (x + (1 / curvatureGraph7 f x) * (unitNormalGraph7 f x).1,
    f x + (1 / curvatureGraph7 f x) * (unitNormalGraph7 f x).2)

/-- 图像 $y=f(x)$ 在 $x$ 处的密切圆半径 $1/\kappa(x)$。 -/
noncomputable def osculatingRadius7 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / curvatureGraph7 f x

/-- 点 $p$ 在圆心为 $c$、半径为 $R$ 的圆上。 -/
def OnCircle7 (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : Prop :=
  (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = R ^ 2

end

end awesome_exams.ma127.final.y2019_spring.p7
