module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2025_spring.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA127 2025 春 期末 选择题 1-3 的给定对象

题面计算两个累次积分之和
$$\int_{-1}^{0}\int_{-x}^{2-x^{2}}(1-xy)\,dy\,dx
 +\int_{0}^{1}\int_{x}^{2-x^{2}}(1-xy)\,dy\,dx.$$
这里分别按区间积分定义左半与右半部分，`integral13` 为其和。
-/

/-- 左半部分
$\int_{-1}^{0}\int_{-x}^{2-x^{2}}(1-xy)\,dy\,dx$。 -/
noncomputable def integral13Left : ℝ :=
  ∫ x in (-1 : ℝ)..0,
    ∫ y in (-x)..(2 - x ^ 2), (1 - x * y)

/-- 右半部分
$\int_{0}^{1}\int_{x}^{2-x^{2}}(1-xy)\,dy\,dx$。 -/
noncomputable def integral13Right : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ∫ y in x..(2 - x ^ 2), (1 - x * y)

/-- 题面两个累次积分之和。 -/
noncomputable def integral13 : ℝ :=
  integral13Left + integral13Right

end

end awesome_exams.ma127.final.y2025_spring.p1_3
