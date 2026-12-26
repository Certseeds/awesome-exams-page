module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 填空题 2-1 的给定概念

题面：若事件 $A$ 或 $B$ 恰有一个发生的概率为 $0.3$（即
$P(A\bar B)+P(\bar A B)=0.3$），且 $P(A)+P(B)=0.5$，则 $A,B$ 中至少有一个
不发生的概率为 $\underline{\quad\quad\quad}$。

答案：$9/10=0.9$。因为
$P(A\bar B)+P(\bar A B)=P(A)+P(B)-2P(AB)$，所以
$$0.3=0.5-2P(AB)\quad\Longrightarrow\quad P(AB)=0.1.$$
至少一个不发生的事件为 $(A\cap B)^c=A^c\cup B^c$，故其概率为
$$P(A^c\cup B^c)=1-P(AB)=0.9=\frac9{10}.$$
-/

/-- 事件 $A,B$ 恰有一个发生的概率 $P(A\bar B)+P(\bar A B)$。 -/
noncomputable def exactlyOneProb21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ Bᶜ) + P.real (Aᶜ ∩ B)

/-- $A,B$ 中至少有一个不发生的概率 $P(A^c\cup B^c)$。 -/
noncomputable def atLeastOneNotProb21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (Aᶜ ∪ Bᶜ)

end

end awesome_exams.ma212.midterm.y2020_unknown.p2_1
