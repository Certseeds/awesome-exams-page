module

public import awesome_exams.ma212.final.y2023_spring.p3_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 解答题 3-1

原题面：已知某班有 $90\%$ 的学生考试及格，$10\%$ 的学生不及格。经发现在
考试及格的学生中有 $90\%$ 按时交作业，而在不及格的学生中只有 $10\%$ 按时交
作业。现从中随机抽取一位学生。
(1) 求抽取到的这位学生是按时交作业的概率。
(2) 若已知抽到的这位学生是按时交作业的，求他考试及格的概率。

独立计算：设 $A$ 为“考试及格”，$B$ 为“按时交作业”，则
$P(A)=0.9,\ P(A^c)=0.1$，
$P(B\mid A)=0.9,\ P(B\mid A^c)=0.1$。
(1) 由全概率公式
$$P(B)=P(B\mid A)P(A)+P(B\mid A^c)P(A^c)
=0.9\times0.9+0.1\times0.1=0.81+0.01=0.82=\frac{41}{50}.$$
(2) 由贝叶斯公式
$$P(A\mid B)=\frac{P(B\mid A)P(A)}{P(B)}
=\frac{0.9\times0.9}{0.82}=\frac{0.81}{0.82}=\frac{81}{82}.$$
答案：(1) $\frac{41}{50}$；(2) $\frac{81}{82}$。
-/

/-- 3-1(1)：按时交作业的概率为 $41/50$。 -/
abbrev p3_1_1_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 9 / 10 → P.real Aᶜ = 1 / 10 →
    condProb31 P B A = 9 / 10 → condProb31 P B Aᶜ = 1 / 10 →
    P.real B = 41 / 50

/-- 3-1(2)：已知按时交作业时，考试及格的条件概率为 $81/82$。 -/
abbrev p3_1_2_stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 9 / 10 → P.real Aᶜ = 1 / 10 →
    condProb31 P B A = 9 / 10 → condProb31 P B Aᶜ = 1 / 10 →
    condProb31 P A B = 81 / 82

/-- 第 3-1 题：两个小问的结论同时成立。 -/
abbrev p3_1_stmt : Prop := p3_1_1_stmt ∧ p3_1_2_stmt

end

end awesome_exams.ma212.final.y2023_spring.p3_1
