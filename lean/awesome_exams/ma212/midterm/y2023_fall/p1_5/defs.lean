module

public import Mathlib.Probability.Distributions.Gaussian.Real

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_5

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-5 的给定对象

原题面：随机变量 $X,Y$ 相互独立，且 $X\sim N(0,1)$、$Y\sim N(1,1)$，
则下列结论正确的是（ ）
(A) $P(X-Y\le0)=0.5$；(B) $P(X-Y\le1)=0.5$；
(C) $P(X+Y\le0)=0.5$；(D) $P(X+Y\le1)=0.5$。

独立核算与答案：$X-Y\sim N(-1,2)$，$X+Y\sim N(1,2)$。
- $P(X-Y\le0)=\Phi(1/\sqrt2)\approx0.76\ne0.5$（A 错）；
- $P(X-Y\le1)=\Phi(\sqrt2)\approx0.92\ne0.5$（B 错）；
- $P(X+Y\le0)=\Phi(-1/\sqrt2)\approx0.24\ne0.5$（C 错）；
- $P(X+Y\le1)=\Phi(0)=0.5$（D 对）。
故正确选项为 (D)。

建模说明：`jointMeasure15` 为两个正态分布的乘积测度；命题断言 (D)
中的概率等于 $1/2$，并断言其余三个选项的概率不等于 $1/2$。
-/

/-- $X\sim N(0,1)$、$Y\sim N(1,1)$ 相互独立的联合测度。 -/
noncomputable def jointMeasure15 : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal 0 1).prod
    (ProbabilityTheory.gaussianReal 1 1)

end

end awesome_exams.ma212.midterm.y2023_fall.p1_5
