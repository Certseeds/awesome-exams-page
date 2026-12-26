module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_4

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-4 的给定对象

原题面：设随机变量 $Y$ 服从参数为 $1$ 的指数分布，$a$ 为常数且 $a>0$，
求 $P\{Y\ge a+1\mid Y>a\}$。

独立核算与答案：$Y\sim\mathrm{Exp}(1)$ 的分布满足
$P(Y>t)=e^{-t}$（$t\ge0$）；指数分布连续，端点不影响概率。
故
$$P(Y\ge a+1\mid Y>a)
=\frac{P(Y\ge a+1)}{P(Y>a)}
=\frac{e^{-(a+1)}}{e^{-a}}=e^{-1}.$$
这也是指数分布的无记忆性。

建模约定：`expMeasure24` 为参数 $1$ 的指数分布 `ProbabilityTheory.expMeasure 1`；
`condProb24 A B` 表示 $P(A\mid B)=P(A\cap B)/P(B)$。
-/

/-- 参数为 $1$ 的指数分布测度。 -/
noncomputable def expMeasure24 : Measure ℝ :=
  ProbabilityTheory.expMeasure (1 : ℝ)

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb24 (A B : Set ℝ) : ℝ :=
  expMeasure24.real (A ∩ B) / expMeasure24.real B

end

end awesome_exams.ma212.midterm.y2025_spring.p2_4
