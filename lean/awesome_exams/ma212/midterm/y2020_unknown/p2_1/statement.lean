module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import awesome_exams.ma212.midterm.y2020_unknown.p2_1.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-1

原题面：若事件 $A$ 或 $B$ 恰有一个发生的概率为 $0.3$（即
$P(A\bar B)+P(\bar A B)=0.3$），且 $P(A)+P(B)=0.5$，则 $A,B$ 中至少有一个
不发生的概率为 $\underline{\quad\quad\quad}$。

答案：$9/10=0.9$。因为
$P(A\bar B)+P(\bar A B)=P(A)+P(B)-2P(AB)$，所以
$$0.3=0.5-2P(AB)\quad\Longrightarrow\quad P(AB)=0.1.$$
至少一个不发生的事件为 $(A\cap B)^c=A^c\cup B^c$，故其概率为
$$P(A^c\cup B^c)=1-P(AB)=0.9=\frac9{10}.$$
-/

/-- 填空题 2-1：由 $P(A\bar B)+P(\bar A B)=3/10$、$P(A)+P(B)=1/2$
推出 $P(A^c\cup B^c)=9/10$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    exactlyOneProb21 P A B = 3 / 10 →
    P.real A + P.real B = 1 / 2 →
    atLeastOneNotProb21 P A B = 9 / 10

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_1
