module

public import awesome_exams.ma212.midterm.y2022_fall.p2_3.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-3

原题面：已知 $P(A)=1/4$、$P(B\mid A)=1/3$、$P(A\mid B)=1/2$，
求 $P(A\cup B)$。

独立核算与答案：$P(A\cap B)=1/12$，$P(B)=1/6$，
从而 $P(A\cup B)=1/4+1/6-1/12=1/3$。
-/

/-- 填空题 2-3：在给定条件概率下
$P(A\cap B)=1/12$、$P(B)=1/6$ 且 $P(A\cup B)=1/3$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 1 / 4 →
    condProb23 P B A = 1 / 3 →
    condProb23 P A B = 1 / 2 →
    P.real (A ∩ B) = 1 / 12 ∧ P.real B = 1 / 6 ∧
      P.real (A ∪ B) = 1 / 3

end

end awesome_exams.ma212.midterm.y2022_fall.p2_3
