module

public import awesome_exams.ma212.midterm.y2021_spring.p2_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-1

原题面：事件 $A$ 与 $B$ 相互独立，事件 $C$ 与 $A$、$C$ 与 $B$ 均互斥。
又 $P(A)=0.5,\ P(B)=0.4,\ P(C)=0.2$。设 $D$ 为 $A,B,C$ 至少一个发生的事件，
则 $P(D)=\underline{\quad\quad\quad}$。

独立核算与答案：$P(A\cap B)=P(A)P(B)=0.2$，
$P(A\cup B)=P(A)+P(B)-P(A\cap B)=0.7$。
由 $C$ 与 $A\cup B$ 互斥，$P(D)=P(A\cup B)+P(C)=0.7+0.2=0.9$，
故填 $0.9$（即 $\frac9{10}$）。
-/

/-- 填空题 2-1：给定条件下 $P(A\cup B\cup C)=9/10$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B C : Set Ω),
    Assumptions21 P A B C → P.real (A ∪ B ∪ C) = 9 / 10

end

end awesome_exams.ma212.midterm.y2021_spring.p2_1
