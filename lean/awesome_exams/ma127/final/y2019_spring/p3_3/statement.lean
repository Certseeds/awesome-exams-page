module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma127.final.y2019_spring.p3_3

open MeasureTheory
open scoped Interval

@[expose] public section

/-!
# MA127 2019 春 期末 填空题 3-3

原题面：
$$\int_0^1\int_y^1\frac{\tan x}{x}\,dx\,dy=\underline{\quad\quad\quad}.$$

答案：$\ln(\sec 1)=-\ln(\cos 1)$。

计算：交换积分次序，
$$\int_0^1\int_y^1\frac{\tan x}{x}\,dx\,dy
  =\int_0^1\frac{\tan x}{x}\left(\int_0^x dy\right)dx
  =\int_0^1\tan x\,dx
  =-\ln(\cos 1)=\ln(\sec 1).$$

形式化约定：命题直接断言该累次区间积分等于 $\ln(1/\cos 1)$。
-/

/-- 第 3-3 题：
$\int_0^1\int_y^1\dfrac{\tan x}{x}\,dx\,dy=\ln(\sec 1)$。 -/
abbrev p3_3_stmt : Prop :=
  (∫ y in (0 : ℝ)..1, (∫ x in y..1, Real.tan x / x)) =
    Real.log (1 / Real.cos 1)

end

end awesome_exams.ma127.final.y2019_spring.p3_3
