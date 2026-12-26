module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p1_3

open MeasureTheory
open scoped NNReal

@[expose] public section

/-!
# MA212 2023 秋 期中 选择题 1-3 的给定对象

原题面：随机变量 $X$ 服从参数为 $1$ 的指数分布，即 $X\sim\mathrm{Exp}(1)$，
$a>0$ 为常数，则 $P(X\le a+1\mid X>a)$ 等于（ ）
(A) $1-e^{-1}$；(B) $e^{-1}$；(C) $1-e^{-a}$；(D) $e^{-a}$。

独立核算与答案：指数分布无记忆性给出
$$P(X\le a+1\mid X>a)=\frac{P(a<X\le a+1)}{P(X>a)}
=\frac{e^{-a}-e^{-(a+1)}}{e^{-a}}=1-e^{-1}.$$
正确选项为 (A)。

建模说明：`exp1Measure13` 为 Mathlib 中参数 $1$ 的指数分布测度
`ProbabilityTheory.expMeasure 1`，`condProb13` 为条件概率
$P(A\mid B)=P(A\cap B)/P(B)$。
-/

/-- 参数为 $1$ 的指数分布测度 $\mathrm{Exp}(1)$。 -/
noncomputable def exp1Measure13 : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb13 (A B : Set ℝ) : ℝ :=
  exp1Measure13.real (A ∩ B) / exp1Measure13.real B

end

end awesome_exams.ma212.midterm.y2023_fall.p1_3
