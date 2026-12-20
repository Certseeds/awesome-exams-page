module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace awesome_exams.ma117.final.y2018_fall.p13

open Filter MeasureTheory
open scoped Topology Interval

@[expose] public section

/-!
# MA117 2018 秋 期末 第十三题（反常积分参数与求值）的给定对象

题面积分
$$\int_1^{+\infty}\left(\frac{ax}{x^2+1}-\frac{1}{2x}\right)\,dx.$$

这里定义被积函数 `integrand a` 与反常积分收敛谓词
`ImproperConvergesAtTop`：部分积分 $\int_1^r$ 当 $r\to+\infty$ 时有有限实数极限。
-/

/-- 第 13 题的被积函数 $\dfrac{ax}{x^2+1}-\dfrac{1}{2x}$。 -/
noncomputable def integrand (a x : ℝ) : ℝ :=
  a * x / (x ^ 2 + 1) - 1 / (2 * x)

/-- 反常积分 $\int_{\mathrm{lo}}^{+\infty}g(x)\,dx$ 收敛：
存在有限实数 $L$ 使 $\int_{\mathrm{lo}}^r g(x)\,dx\to L$（$r\to+\infty$）。 -/
def ImproperConvergesAtTop (g : ℝ → ℝ) (lo : ℝ) : Prop :=
  ∃ L : ℝ, Tendsto (fun r : ℝ => ∫ x in lo..r, g x) atTop (𝓝 L)

end

end awesome_exams.ma117.final.y2018_fall.p13
