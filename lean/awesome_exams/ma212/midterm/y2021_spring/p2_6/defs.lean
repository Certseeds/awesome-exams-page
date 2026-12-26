module

public import Mathlib.Probability.Distributions.Exponential

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_6

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-6 的给定对象

原题面：设随机变量 $Y$ 服从参数为 $1$ 的指数分布。若常数 $a>0$，
则 $P\{Y\le a+1\mid Y>a\}=\underline{\quad\quad\quad}$。

独立核算与答案：$Y\sim\mathrm{EXP}(1)$，对 $t\ge0$ 有 $P(Y>t)=e^{-t}$。
故
$$P(Y\le a+1\mid Y>a)
=\frac{P(a<Y\le a+1)}{P(Y>a)}
=\frac{e^{-a}-e^{-(a+1)}}{e^{-a}}
=1-e^{-1}.$$
端点 $a$ 与 $a+1$ 的取法对连续分布无影响；这里把事件
$\{Y\le a+1\}\cap\{Y>a\}$ 写成半开区间 $(a,a+1]$，即 `Set.Ioc a (a+1)`。
-/

/-- 参数为 $1$ 的指数分布测度。 -/
noncomputable def expMeasure26 : Measure ℝ :=
  expMeasure 1

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb26 (A B : Set ℝ) : ℝ :=
  expMeasure26.real (A ∩ B) / expMeasure26.real B

end

end awesome_exams.ma212.midterm.y2021_spring.p2_6
