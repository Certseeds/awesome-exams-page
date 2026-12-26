module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-6 的给定对象

原题面：设随机变量 $X\sim N(0,1)$，求 $Y=-3X+2$ 的分布。

独立核算与答案：$X$ 的均值为 $0$、方差为 $1$。线性变换后
$$E[Y]=-3\cdot0+2=2,\qquad
\operatorname{Var}(Y)=(-3)^2\operatorname{Var}(X)=9,$$
且正态变量的线性变换仍为正态，故
$$Y=-3X+2\sim N(2,9).$$

建模约定：`gaussianReal μ v` 的第二参数 $v$ 为方差；
`lawX26` 为 $N(0,1)$，`lawY26` 为 $Y=-3X+2$ 的推前测度。
-/

/-- $X\sim N(0,1)$ 的分布测度。 -/
noncomputable def lawX26 : Measure ℝ :=
  gaussianReal (0 : ℝ) (1 : ℝ≥0)

/-- $Y=-3X+2$ 的分布测度（$X\sim N(0,1)$）。 -/
noncomputable def lawY26 : Measure ℝ :=
  lawX26.map (fun x : ℝ => -3 * x + 2)

end

end awesome_exams.ma212.midterm.y2022_fall.p2_6
