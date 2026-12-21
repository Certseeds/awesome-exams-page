module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p9

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 第 9 题（二重积分换元）的给定对象

三角形区域
$$D=\{(x,y):x\ge0,\ y\ge0,\ x+y\le2\}.$$
被积函数 $e^{(y-x)/(y+x)}$（在原点处分母为 $0$，但原点为测度零集，
不影响积分）。

取换元
$$u=y-x,\qquad v=y+x,$$
则 $x=(v-u)/2$、$y=(u+v)/2$，雅可比绝对值
$\left|\partial(x,y)/\partial(u,v)\right|=\frac12$；
区域变为 $0\le v\le2$、$-v\le u\le v$，积分化为
$$\int_0^2\int_{-v}^{v}e^{u/v}\cdot\frac12\,du\,dv.$$
-/

/-- 第 9 题的三角形区域 $D$。 -/
def region9 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 2}

/-- 第 9 题的被积函数 $e^{(y-x)/(y+x)}$（Lean 中除以 $0$ 约定为 $0$，
原点处取值为 $e^0=1$，不影响测度零集上的积分）。 -/
noncomputable def integrand9 (p : ℝ × ℝ) : ℝ :=
  Real.exp ((p.2 - p.1) / (p.2 + p.1))

/-- 原二重积分 $\iint_D e^{(y-x)/(y+x)}\,dx\,dy$。 -/
noncomputable def doubleIntegral9 : ℝ :=
  ∫ p in region9, integrand9 p

/-- 换元 $(u,v)=(y-x,y+x)$ 后的累次积分
$\int_0^2\int_{-v}^{v}e^{u/v}\frac12\,du\,dv$。 -/
noncomputable def transformedIntegral9 : ℝ :=
  ∫ v in (0 : ℝ)..2,
    ∫ u in (-v)..v, Real.exp (u / v) / 2

end

end awesome_exams.ma127.final.y2019_spring.p9
