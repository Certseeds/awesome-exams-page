module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2020_spring_2.p4

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2020 春 期末（第二套）4 的给定对象

极坐标曲线 $r=\sin^{3}(\theta/3)$（$0\le\theta\le\frac\pi4$）及其弧长。
极坐标曲线弧长公式为
$$L=\int_a^b\sqrt{r(\theta)^2+\left(\frac{dr}{d\theta}\right)^2}\,d\theta.$$
-/

/-- 极坐标曲线的半径函数 $r(\theta)=\sin^3(\theta/3)$。 -/
noncomputable def polarCurve4 (θ : ℝ) : ℝ :=
  (Real.sin (θ / 3)) ^ 3

/-- 极坐标弧长被积函数 $\sqrt{r^2+(r')^2}$。 -/
noncomputable def arcLengthIntegrand4 (θ : ℝ) : ℝ :=
  Real.sqrt (polarCurve4 θ ^ 2 + (deriv polarCurve4 θ) ^ 2)

/-- 极坐标曲线在 $0\le\theta\le\frac\pi4$ 上的弧长。 -/
noncomputable def polarArcLength4 : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 4), arcLengthIntegrand4 θ

end

end awesome_exams.ma127.final.y2020_spring_2.p4
