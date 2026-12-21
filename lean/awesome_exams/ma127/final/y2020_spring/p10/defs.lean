module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring.p10

open MeasureTheory

@[expose] public section

/-!
# MA127 2020 春 期末 第 10 题的给定对象

原题面：计算曲线积分
$\int_L \sin 2x\,dx+2(x^2-1)y\,dy$，
其中 $L$ 是曲线 $y=\sin x$，从 $(0,0)$ 到 $(\pi,0)$。

形式化口径：曲线参数化为 $\mathbf r(t)=(t,\sin t)$，$t\in[0,\pi]$；
$dx=x'(t)\,dt$、$dy=y'(t)\,dt$；
线积分按 $\int_0^\pi\bigl(P(\mathbf r(t))x'(t)+Q(\mathbf r(t))y'(t)\bigr)dt$
定义，其中 $P(x,y)=\sin2x$、$Q(x,y)=2(x^2-1)y$。
-/

/-- 路径 $L$ 的参数化 $(t,\sin t)$。 -/
noncomputable def curve10 (t : ℝ) : ℝ × ℝ :=
  (t, Real.sin t)

/-- $x'(t)$。 -/
noncomputable def curveDx10 (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => (curve10 s).1) t

/-- $y'(t)$。 -/
noncomputable def curveDy10 (t : ℝ) : ℝ :=
  deriv (fun s : ℝ => (curve10 s).2) t

/-- 微分形式的 $dx$ 分量 $P(x,y)=\sin2x$。 -/
noncomputable def P10 (x _y : ℝ) : ℝ :=
  Real.sin (2 * x)

/-- 微分形式的 $dy$ 分量 $Q(x,y)=2(x^2-1)y$。 -/
def Q10 (x y : ℝ) : ℝ :=
  2 * (x ^ 2 - 1) * y

/-- 沿参数化曲线的被积函数
$P(x,y)x'(t)+Q(x,y)y'(t)$。 -/
noncomputable def lineIntegrand10 (t : ℝ) : ℝ :=
  P10 (curve10 t).1 (curve10 t).2 * curveDx10 t +
    Q10 (curve10 t).1 (curve10 t).2 * curveDy10 t

/-- 第 10 题的曲线积分 $\int_L P\,dx+Q\,dy$。 -/
noncomputable def lineIntegral10 : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, lineIntegrand10 t

end

end awesome_exams.ma127.final.y2020_spring.p10
