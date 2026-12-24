module

public import awesome_exams.ma212.final.y2023_spring.p2_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-1

原题面：设 $A$ 和 $B$ 为两事件，且 $P(A)=0.4,\ P(B)=0.4,\ P(A\mid B)=0.5$，
则 $P(A\cup B)=\underline{\quad\quad\quad}$。

独立计算：
$$P(A\cap B)=P(A\mid B)P(B)=0.5\times0.4=0.2,$$
$$P(A\cup B)=P(A)+P(B)-P(A\cap B)=0.4+0.4-0.2=0.6=\frac35.$$
答案：$\frac35$。
-/

/-- 2-1 题：由给定三个概率值可推出 $P(A\cup B)=3/5$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real A = 2 / 5 →
    P.real B = 2 / 5 →
    condProb21 P A B = 1 / 2 →
    P.real (A ∪ B) = 3 / 5

end

end awesome_exams.ma212.final.y2023_spring.p2_1
