module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-1 的给定对象

原题面：事件 $A$ 与 $B$ 相互独立，事件 $C$ 与 $A$、$C$ 与 $B$ 均互斥。
又 $P(A)=0.5,\ P(B)=0.4,\ P(C)=0.2$。设 $D$ 为 $A,B,C$ 至少一个发生的事件，
则 $P(D)=\underline{\quad\quad\quad}$。

独立核算与答案：$A,B$ 独立给出 $P(A\cap B)=P(A)P(B)=0.5\times0.4=0.2$。
由容斥原理，$P(A\cup B)=0.5+0.4-0.2=0.7$。
又 $C$ 与 $A$、$C$ 与 $B$ 互斥，故 $C\cap(A\cup B)=\varnothing$，于是
$$P(D)=P(A\cup B\cup C)=P(A\cup B)+P(C)=0.7+0.2=0.9=\frac9{10}.$$
-/

/-- 填空题 2-1 的事件条件：$A,B,C$ 可测，$A,B$ 独立，
$C$ 与 $A$、$B$ 均互斥，且概率分别为 $1/2,2/5,1/5$。 -/
def Assumptions21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C : Set Ω) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ MeasurableSet C ∧
    P.real A = 1 / 2 ∧ P.real B = 2 / 5 ∧ P.real C = 1 / 5 ∧
    P.real (A ∩ B) = P.real A * P.real B ∧
    Disjoint A C ∧ Disjoint B C

end

end awesome_exams.ma212.midterm.y2021_spring.p2_1
