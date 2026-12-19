module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p4

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期末 第 4 题的给定对象

题面的第二型曲线积分为
$$\int_r x^2\ln y\,dx+\frac{x^3}{3y}\,dy,$$
其中 $r$ 是曲线 $\sqrt{x^3}+\sqrt{y^3}=9$ 从 $(1,4)$ 到 $(4,1)$ 的一段。
-/

/-- 曲线方程 $\sqrt{x^3}+\sqrt{y^3}=9$。 -/
def onCurve (p : ℝ × ℝ) : Prop :=
  Real.sqrt (p.1 ^ 3) + Real.sqrt (p.2 ^ 3) = 9

/-- 向量场的 $P$ 分量 $P(x,y)=x^2\ln y$。 -/
noncomputable def P (x y : ℝ) : ℝ :=
  x ^ 2 * Real.log y

/-- 向量场的 $Q$ 分量 $Q(x,y)=\dfrac{x^3}{3y}$。 -/
noncomputable def Q (x y : ℝ) : ℝ :=
  x ^ 3 / (3 * y)

/-- 沿可微参数化曲线 $(\gamma,\gamma')$ 在区间 $[a,b]$ 上的第二型曲线积分
$$\int_a^b \bigl(P(\gamma(t))\gamma_1'(t)+Q(\gamma(t))\gamma_2'(t)\bigr)\,dt.$$ -/
noncomputable def lineIntegral (γ γ' : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    P (γ t).1 (γ t).2 * (γ' t).1 + Q (γ t).1 (γ t).2 * (γ' t).2

end

end awesome_exams.ma102a.final.y2024_spring.p4
