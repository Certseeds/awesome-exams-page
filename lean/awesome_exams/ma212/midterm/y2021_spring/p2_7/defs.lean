module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_7

open MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-7 的给定对象

原题面：设两个独立随机变量 $X,Y$ 分别服从正态分布 $N(0,1)$ 与 $N(1,1)$，
则 $P\{X+Y\le1\}=\underline{\quad\quad\quad}$。

独立核算与答案：独立正态变量之和仍为正态，
$X+Y\sim N(0+1,1+1)=N(1,2)$，其分布关于均值 $1$ 对称，
故 $P(X+Y\le1)=1/2$。
-/

/-- 独立 $X\sim N(0,1)$、$Y\sim N(1,1)$ 的联合分布测度。 -/
noncomputable def normalPair27 : Measure (ℝ × ℝ) :=
  (gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod (gaussianReal (1 : ℝ) (1 : ℝ≥0))

end

end awesome_exams.ma212.midterm.y2021_spring.p2_7
