module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_6

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-6 的给定对象

题面：设 $X\sim N(\mu,\sigma_1^2)$、$Y\sim N(2\mu,\sigma_2^2)$ 且相互独立。
若 $P(X-Y\ge1)=1/2$，求 $\mu$。

答案：$\mu=-1$。因为 $X-Y\sim N(\mu-2\mu,\sigma_1^2+\sigma_2^2)
=N(-\mu,\sigma_1^2+\sigma_2^2)$，其分布关于均值 $-\mu$ 对称；
$P(X-Y\ge1)=1/2$ 表明 $1$ 为中位数，故 $-\mu=1$，即 $\mu=-1$。
-/

/-- $X\sim N(\mu,v_1)$ 与 $Y\sim N(2\mu,v_2)$ 独立的联合分布测度，
其中 $v_1=\sigma_1^2,\ v_2=\sigma_2^2$ 为方差。 -/
noncomputable def normalPair26 (mu : ℝ) (v1 v2 : ℝ≥0) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal mu v1).prod
    (ProbabilityTheory.gaussianReal (2 * mu) v2)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_6
