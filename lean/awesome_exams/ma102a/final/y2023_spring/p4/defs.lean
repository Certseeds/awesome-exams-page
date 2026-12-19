module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2023_spring.p4

@[expose] public section

/-!
# MA102a 2023 春 期末 第 4 题的给定对象

题面：计算曲线积分 $\int_L x^2y\,dx+x^3\,dy$，其中 $L$ 为
$x^3+y^3=1$ 在第一象限中的部分，从 $(1,0)$ 到 $(0,1)$。

将曲线 $L$ 参数化为 $(x(y),y)$，$y\in[0,1]$，其中
$x(y)=(1-y^3)^{1/3}$；当 $y=0$ 时为 $(1,0)$，当 $y=1$ 时为 $(0,1)$，
方向正确。曲线积分按参数化公式
$$\int_L P\,dx+Q\,dy=\int_0^1\bigl(P(x(y),y)x'(y)+Q(x(y),y)\bigr)\,dy$$
严格定义。端点 $y=1$ 处 $x'(y)$ 无有限导数（曲线切向竖直），但端点为单点，
不影响 Lebesgue 积分；在 $[0,1)$ 上恒有 $x(y)^2x'(y)=-y^2$。
-/

/-- 曲线 $x^3+y^3=1$ 第一象限部分的 $x$ 坐标函数 $x(y)=(1-y^3)^{1/3}$。 -/
noncomputable def x4 (y : ℝ) : ℝ :=
  (1 - y ^ 3) ^ ((1 : ℝ) / 3)

/-- 第 4 题曲线积分的被积函数
$P(x(y),y)x'(y)+Q(x(y),y)=x(y)^2y\,x'(y)+x(y)^3$。 -/
noncomputable def lineIntegrand4 (y : ℝ) : ℝ :=
  (x4 y) ^ 2 * y * deriv x4 y + (x4 y) ^ 3

/-- 第 4 题的曲线积分 $\int_L x^2y\,dx+x^3\,dy$。 -/
noncomputable def lineIntegral4 : ℝ :=
  ∫ y in (0 : ℝ)..1, lineIntegrand4 y

end

end awesome_exams.ma102a.final.y2023_spring.p4
