module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 解答题 3-1 的给定对象

原题面：学生从 4 个选项中选择 1 个答案。事先知道答案时会选对，
事先不知道答案时随机选择。已知所选选项为正确答案，求以下情形中
学生事先知道答案的概率：
(a) 事先知道答案的概率为 $0.5$；
(b) 事先知道答案的概率为 $0.2$。

独立核算与答案：设 $A$ 为“答对”、$B$ 为“事先知道答案”。则
$P(A\mid B)=1$，$P(A\mid B^c)=\frac14$。由贝叶斯公式，
$$P(B\mid A)=\frac{P(B)P(A\mid B)}
{P(B)P(A\mid B)+P(B^c)P(A\mid B^c)}
=\frac{p}{p+(1-p)/4}=\frac{4p}{1+3p},$$
其中 $p=P(B)$。
(a) $p=\frac12$ 时 $P(B\mid A)=\frac{4\cdot(1/2)}{1+3/2}=\frac45=0.8$；
(b) $p=\frac15$（即 $0.2$）时 $P(B\mid A)=\frac{4/5}{1+3/5}=\frac12=0.5$。
-/

/-- 实值条件概率 $P(t\mid s)=P(s\cap t)/P(s)$。 -/
noncomputable def condProbReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (t s : Set Ω) : ℝ :=
  P.real (s ∩ t) / P.real s

/-- 后验概率公式 $\dfrac{4p}{1+3p}$。 -/
noncomputable def posterior31 (p : ℝ) : ℝ :=
  (4 : ℝ) * p / (1 + 3 * p)

end

end awesome_exams.ma212.midterm.y2021_spring.p3_1
