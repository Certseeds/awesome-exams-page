module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_8

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-8 的给定对象

原题面：连续型随机变量 $(X,Y)$ 的联合密度为
$$f(x,y)=\begin{cases}A e^{-(x+y)},&x>0,\ y>0,\\0,&\text{其它}.\end{cases}$$
求 $P\{X<Y\}$。

独立核算与答案：归一化条件
$$1=\int_0^\infty\!\!\int_0^\infty A e^{-(x+y)}\,dy\,dx
=A\left(\int_0^\infty e^{-x}\,dx\right)^2=A,$$
故 $A=1$，且联合密度正是两个独立参数 $1$ 指数分布密度之积。
由联合密度关于 $x,y$ 对称，连续曲线 $x=y$ 无质量，故
$$P(X<Y)=P(Y<X)=\frac12.$$

建模约定：`jointMeasure28 A` 为象限 $x>0,y>0$ 上密度
$A e^{-(x+y)}$ 诱导的测度；`expPair28` 为两个
$\mathrm{EXP}(1)$ 分布测度的乘积（对应 $A=1$ 的情形）。
-/

/-- 联合密度 $A e^{-(x+y)}$（$x>0,y>0$），其它为 $0$。 -/
noncomputable def jointPDF28 (A x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then A * Real.exp (-(x + y)) else 0

/-- 由 `jointPDF28 A` 诱导的平面测度。 -/
noncomputable def jointMeasure28 (A : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (jointPDF28 A p.1 p.2))

/-- 两个独立 $\mathrm{EXP}(1)$ 变量的联合测度。 -/
noncomputable def expPair28 : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure (1 : ℝ)).prod
    (ProbabilityTheory.expMeasure (1 : ℝ))

end

end awesome_exams.ma212.midterm.y2022_fall.p2_8
