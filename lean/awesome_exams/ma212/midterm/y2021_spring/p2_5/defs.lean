module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-5 的给定对象

原题面：设随机变量 $X\sim N(-3,25)$，且 $Y=-2(X+3)$，
则 $Y$ 服从的分布为 $Y\sim\underline{\quad\quad\quad}$。

独立核算与答案：$X\sim N(-3,25)$ 的均值为 $-3$、方差为 $25$。
平移不改变方差，故 $X+3\sim N(0,25)$；乘以 $-2$ 后均值乘 $-2$、
方差乘 $(-2)^2=4$，故
$$Y=-2(X+3)\sim N(0,\ 4\cdot25)=N(0,100).$$

建模约定：`gaussianReal μ v` 的第二参数 `v` 为方差。
-/

/-- $X\sim N(-3,25)$ 的分布测度。 -/
noncomputable def lawX25 : Measure ℝ :=
  gaussianReal (-3 : ℝ) (25 : ℝ≥0)

/-- $Y=-2(X+3)$ 的分布测度（$X\sim N(-3,25)$）。 -/
noncomputable def lawY25 : Measure ℝ :=
  lawX25.map (fun x : ℝ => -2 * (x + 3))

end

end awesome_exams.ma212.midterm.y2021_spring.p2_5
