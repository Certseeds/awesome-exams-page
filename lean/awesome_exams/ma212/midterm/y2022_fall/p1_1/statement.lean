module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-1

原题面：设事件 $A$ 与 $B$ 互斥，则下列哪一项正确？
(A) $P(\overline{A B})=0$；
(B) $P(A B)=P(A)P(B)$；
(C) $P(A)=1-P(B)$；
(D) $P(\bar A\cup\bar B)=1$。

独立核算与答案：互斥即 $A\cap B=\varnothing$，故
$\bar A\cup\bar B=\overline{A\cap B}=\Omega$，
于是 $P(\bar A\cup\bar B)=1$。故正确选项为 (D)。
-/

/-- 选择题 1-1（选项 (D)）：互斥事件 $A,B$ 满足
$P(\bar A\cup\bar B)=1$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B → Disjoint A B →
    P.real (A ∪ B) = P.real A + P.real B →
    P.real (Aᶜ ∪ Bᶜ) = 1

end

end awesome_exams.ma212.midterm.y2022_fall.p1_1
