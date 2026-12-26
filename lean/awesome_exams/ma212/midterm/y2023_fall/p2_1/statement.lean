module

public import awesome_exams.ma212.midterm.y2023_fall.p2_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-1

原题面：设 $A,B,C$ 是三个相互独立的事件，$P(A)=P(B)=1/2$、
$P(C)=1/3$，则 $A,B,C$ 中至多一个发生的概率为
$\underline{\quad\quad\quad}$。

独立核算与答案：由相互独立，
$P(AB)=1/4$、$P(AC)=P(BC)=1/6$、$P(ABC)=1/12$。
从而 $P(A\cup B\cup C)=5/6$，故三个都不发生的概率为 $1/6$；
恰有一个发生的概率为 $1/6+1/6+1/12=5/12$。
至多一个发生的概率为 $1/6+5/12=7/12$。
-/

/-- 填空题 2-1：三事件相互独立、概率分别为 $1/2,1/2,1/3$ 时，
至多一个发生的概率为 $7/12$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B C : Set Ω),
    MeasurableSet A → MeasurableSet B → MeasurableSet C →
    P.real A = 1 / 2 → P.real B = 1 / 2 → P.real C = 1 / 3 →
    mutuallyIndep21 P A B C →
    atMostOne21 P A B C = 7 / 12

end

end awesome_exams.ma212.midterm.y2023_fall.p2_1
