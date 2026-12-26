module

public import awesome_exams.ma212.midterm.y2021_spring.p2_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-2

原题面：设两个事件 $A,B$ 满足 $P(AB)=P(\bar A\bar B)$，
若 $P(A)=p$，则 $P(B)=\underline{\quad\quad\quad}$。

独立核算与答案：设 $a=p,\ b=P(B)$。利用
$P(\bar A\bar B)=1-P(A\cup B)=1-a-b+P(AB)$，
条件 $P(AB)=P(\bar A\bar B)$ 化为
$P(AB)=1-a-b+P(AB)$，从而 $a+b=1$，
即 $P(B)=1-p$。
-/

/-- 填空题 2-2：由 $P(A\cap B)=P(A^c\cap B^c)$ 与 $P(A)=p$
推出 $P(B)=1-p$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (p : ℝ),
    Assumptions22 P A B p → P.real B = 1 - p

end

end awesome_exams.ma212.midterm.y2021_spring.p2_2
