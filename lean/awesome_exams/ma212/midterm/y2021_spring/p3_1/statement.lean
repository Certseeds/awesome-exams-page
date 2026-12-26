module

public import awesome_exams.ma212.midterm.y2021_spring.p3_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-1

原题面：学生从 4 个选项中选择 1 个答案。事先知道答案时会选对，
事先不知道答案时随机选择。已知所选选项为正确答案，求以下情形中
学生事先知道答案的概率：
(a) 事先知道答案的概率为 $0.5$；
(b) 事先知道答案的概率为 $0.2$。

独立核算与答案：设 $A$ 为“答对”、$B$ 为“事先知道答案”，则
$P(A\mid B)=1$、$P(A\mid B^c)=\frac14$。若 $P(B)=p$，由贝叶斯公式
$$P(B\mid A)=\frac{p\cdot1}{p\cdot1+(1-p)\cdot\frac14}
=\frac{4p}{1+3p}.$$
(a) $p=1/2$ 给出 $P(B\mid A)=4/5$；
(b) $p=1/5$ 给出 $P(B\mid A)=1/2$。
-/

/-- 解答题 3-1：在 $P(A\mid B)=1$、$P(A\mid B^c)=1/4$、$P(B)=p$
下，$P(B\mid A)=4p/(1+3p)$；特例 $p=1/2$ 得 $4/5$，
$p=1/5$ 得 $1/2$。 -/
abbrev p3_1_stmt : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (p : ℝ),
    MeasurableSet A → MeasurableSet B → 0 < p → p < 1 →
    P.real B = p →
    condProbReal P A B = 1 →
    condProbReal P A (Bᶜ) = 1 / 4 →
    condProbReal P B A = posterior31 p) ∧
  posterior31 (1 / 2) = 4 / 5 ∧
  posterior31 (1 / 5) = 1 / 2

end

end awesome_exams.ma212.midterm.y2021_spring.p3_1
