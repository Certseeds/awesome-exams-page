module

public import awesome_exams.ma212.midterm.y2022_fall.p1_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-2

原题面：已知 $P(B)=0.7$、$P(A\mid B)=0.4$、$P(A\cup B)=0.8$，
下列哪一项是错误的？
A. $P(A\cap B)=0.28$；B. $P(A)=0.38$；C. $P(AB)>0$；
D. $P(AB)=P(A)P(B)$。

独立核算与答案：$P(A\cap B)=P(A\mid B)P(B)=0.28>0$；
$P(A)=P(A\cap B)+P(A\cup B)-P(B)=0.38$；
而 $P(A)P(B)=0.266\ne0.28=P(A\cap B)$，
故错误选项为 (D)。
-/

/-- 选择题 1-2：由所给条件概率与并集概率推出
$P(A\cap B)=7/25$、$P(A)=19/50$、$P(AB)>0$，
且 $P(AB)\ne P(A)P(B)$（(D) 错误）。 -/
abbrev p1_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real B = 7 / 10 →
    condProb12 P A B = 2 / 5 →
    P.real (A ∪ B) = 4 / 5 →
    P.real (A ∩ B) = 7 / 25 ∧ P.real A = 19 / 50 ∧
      0 < P.real (A ∩ B) ∧
      P.real (A ∩ B) ≠ P.real A * P.real B

end

end awesome_exams.ma212.midterm.y2022_fall.p1_2
