module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2024_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA127 2024 春 期末 填空题 2-2 的给定对象

题面要求交换累次积分
$$\int_{-1}^{0}\int_{1-y}^{2} f(x,y)\,dx\,dy$$
的积分次序。原积分区域为
$$R=\{(x,y)\mid -1\le y\le0,\ 1-y\le x\le2\}
   =\{(x,y)\mid 1\le x\le2,\ 1-x\le y\le0\},$$
故交换次序后应为
$$\int_{1}^{2}\int_{1-x}^{0} f(x,y)\,dy\,dx.$$
这里 `original22` 与 `reversed22` 分别按上述两式定义；
命题断言对任意连续 $f$ 两者相等（连续函数在紧区域上可积，
可由 Fubini 定理验证）。
-/

/-- 原累次积分 $\int_{-1}^{0}\int_{1-y}^{2} f(x,y)\,dx\,dy$。 -/
noncomputable def original22 (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..0, ∫ x in (1 - y)..2, f (x, y)

/-- 交换积分次序后的累次积分
$\int_{1}^{2}\int_{1-x}^{0} f(x,y)\,dy\,dx$。 -/
noncomputable def reversed22 (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..2, ∫ y in (1 - x)..0, f (x, y)

end

end awesome_exams.ma127.final.y2024_spring.p2_2
