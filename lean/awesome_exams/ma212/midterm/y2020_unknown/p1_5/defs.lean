module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_5

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-5 的给定对象

题面：设 $X\sim N(0,1)$、$Y\sim N(1,1)$ 且相互独立，求正确选项：
(A) $P(X+Y\le0)=1/2$；(B) $P(X+Y\le1)=1/2$；
(C) $P(X-Y\le0)=1/2$；(D) $P(X-Y\le1)=1/2$。

答案：(B)。$X+Y\sim N(1,2)$，其均值 $1$ 是对称中心，故
$P(X+Y\le1)=1/2$。其余选项由均值不同可知均不为 $1/2$：
$P(X+Y\le0)<1/2$；$X-Y\sim N(-1,2)$，故
$P(X-Y\le0)=\Phi(1/\sqrt2)\ne1/2$，
$P(X-Y\le1)=\Phi(\sqrt2)\ne1/2$。
-/

/-- 独立 $X\sim N(0,1)$、$Y\sim N(1,1)$ 的联合分布测度。 -/
noncomputable def normalPair15 : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod
    (ProbabilityTheory.gaussianReal (1 : ℝ) (1 : ℝ≥0))

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_5
