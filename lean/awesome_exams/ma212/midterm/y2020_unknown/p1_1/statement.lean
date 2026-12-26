module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.CompletePartialOrder
public import awesome_exams.ma212.midterm.y2020_unknown.p1_1.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-1

原题面：设 $A$ 与 $B$ 为互斥事件，且 $P(A)>0,\ P(B)>0$，则下列结论正确的是
(A) $P(B\mid A)>0$、(B) $P(A\mid B)=P(A)$、(C) $P(A\mid B)=0$、
(D) $P(AB)=P(A)P(B)$。

答案：(C)。由互斥得 $A\cap B=\varnothing$，故 $P(A\cap B)=0$；又 $P(B)>0$，
从而 $P(A\mid B)=0$。其余选项的反例：取样本空间为两点均匀分布，
$A,B$ 为两个不同单点事件，则 $P(A)=P(B)=1/2>0$ 且互斥，此时
$P(B\mid A)=0$ 而非 $>0$（(A) 错）；$P(A\mid B)=0\ne1/2=P(A)$（(B) 错）；
$P(A\cap B)=0\ne(1/2)^2=P(A)P(B)$（(D) 错）。
-/

/-- 选择题 1-1：互斥正概率事件 $A,B$ 满足 $P(A\mid B)=0$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B → Disjoint A B →
    0 < P.real A → 0 < P.real B →
    condProb11 P A B = 0

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_1
