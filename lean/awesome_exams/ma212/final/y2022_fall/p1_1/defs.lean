module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_1

open MeasureTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-1 的给定概念

原题面：假设 $A$ 和 $B$ 是两个随机事件，且 $P(A\mid B)=0.6$，
$P(B\mid A)=0.5$，$P(A\cup B)=0.8$。则 $P(A)$ 的值为（ ）。
选项：A. 0.6，B. 0.5，C. 0.4，D. 0.3。

独立计算：
设 $p=P(A)$，$q=P(B)$，则 $P(A\cap B)=0.6q=0.5p$，故 $q=\frac56p$；
$$P(A\cup B)=p+q-P(A\cap B)=p+\frac56p-\frac12p=\frac43p.$$
由 $\frac43p=0.8$ 得 $p=0.6$，即正确选项为 **A**。

形式化约定：条件概率采用 Mathlib 的 `ProbabilityTheory.cond` 定义的
$\mu[t\mid s]=(\mu s)^{-1}\mu(s\cap t)$，并取其 `ENNReal.toReal`；
`condProb μ s t` 表示 $P(t\mid s)$。事件均为可测集，概率以 `μ.real` 读出。
-/

/-- 条件概率的实数版本：`condProb μ s t` 表示在概率测度 `μ` 下
$P(t\mid s) = \mu[t\mid s]$。 -/
noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s t : Set Ω) : ℝ :=
  (ProbabilityTheory.cond μ s t).toReal

end

end awesome_exams.ma212.final.y2022_fall.p1_1
