module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2023_spring.p2_5

open MeasureTheory

@[expose] public section

/-!
# MA127 2023 春 期末 填空题 2-5 的给定对象

题面：计算累次积分
$$\int_0^1\int_x^1 x e^{-y^3}\,dy\,dx.$$
这里按区间积分定义；被积函数连续，交换积分次序后区域为
$0\le x\le y\le1$。
-/

/-- 题设累次积分 $\int_0^1\int_x^1 x e^{-y^3}\,dy\,dx$。 -/
noncomputable def integral25 : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in x..1, x * Real.exp (-(y ^ 3))

end

end awesome_exams.ma127.final.y2023_spring.p2_5
