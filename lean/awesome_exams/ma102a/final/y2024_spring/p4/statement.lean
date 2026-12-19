module

public import awesome_exams.ma102a.final.y2024_spring.p4.defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

namespace awesome_exams.ma102a.final.y2024_spring.p4

open MeasureTheory

@[expose] public section

/-!
# MA102a 2024 春 期末 第 4 题

题面：计算曲线积分
$$\int_r x^2\ln y\,dx+\frac{x^3}{3y}\,dy,$$
其中 $r$ 是曲线 $\sqrt{x^3}+\sqrt{y^3}=9$ 从 $(1,4)$ 到 $(4,1)$ 的一段。

形式化约定：

- 用可微参数化 $\gamma:[a,b]\to\mathbb{R}^2$ 及其导函数 $\gamma'$ 表示曲线段，
  端点条件为 $\gamma(a)=(1,4)$、$\gamma(b)=(4,1)$；
- 曲线位于 $y>0$ 半平面（$\ln y$ 有定义），且其像位于题设曲线上；
- 结论为积分值 $-\dfrac{2}{3}\ln 2$。
-/

/-- 第 4 题：曲线积分 $\int_r x^2\ln y\,dx+\frac{x^3}{3y}\,dy=-\frac23\ln 2$。 -/
abbrev p4_stmt : Prop :=
  ∀ (γ γ' : ℝ → ℝ × ℝ) (a b : ℝ),
    a ≤ b →
    (∀ t : ℝ, HasDerivAt γ (γ' t) t) →
    Continuous γ' →
    γ a = (1, 4) →
    γ b = (4, 1) →
    (∀ t ∈ Set.uIcc a b, 0 < (γ t).2) →
    (∀ t ∈ Set.uIcc a b, onCurve (γ t)) →
    lineIntegral γ γ' a b = -(2 / 3) * Real.log 2

end

end awesome_exams.ma102a.final.y2024_spring.p4
