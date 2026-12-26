module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_7

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-7 的给定对象

题面：连续型随机变量 $X$ 的密度为
$f(x)=e^{-x}\ (x>0)$，$f(x)=0\ (x\le0)$，求 $P(X\le2\mid X\ge1)$。

答案：$1-e^{-1}$。该密度即参数 $1$ 的指数分布 $\mathrm{EXP}(1)$，于是
$$P(X\le2\mid X\ge1)
=\frac{P(1\le X\le2)}{P(X\ge1)}
=\frac{e^{-1}-e^{-2}}{e^{-1}}
=1-e^{-1}.$$
-/

/-- 参数为 $1$ 的指数分布测度 $\mathrm{EXP}(1)$。 -/
noncomputable def exp1Measure27 : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb27 (A B : Set ℝ) : ℝ :=
  exp1Measure27.real (A ∩ B) / exp1Measure27.real B

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_7
