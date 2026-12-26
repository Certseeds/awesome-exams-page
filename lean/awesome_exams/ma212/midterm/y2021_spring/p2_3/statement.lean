module

public import awesome_exams.ma212.midterm.y2021_spring.p2_3.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-3

原题面：设两个事件 $A,B$ 相互独立，二者都不发生的概率为 $1/9$，
$A$ 发生而 $B$ 不发生的概率等于 $B$ 发生而 $A$ 不发生的概率，
则 $P(A)=\underline{\quad\quad\quad}$。

独立核算与答案：令 $a=P(A),\ b=P(B)$。独立性给出 $P(A\cap B)=ab$，
故 $P(A^c\cap B^c)=(1-a)(1-b)=1/9$。又
$P(A\cap B^c)=a(1-b)$ 与 $P(A^c\cap B)=b(1-a)$ 相等，
得 $a=b$。由 $(1-a)^2=1/9$ 及 $a\le1$ 得 $a=2/3$，
故填 $\frac23$。
-/

/-- 填空题 2-3：给定条件下 $P(A)=2/3$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    Assumptions23 P A B → P.real A = 2 / 3

end

end awesome_exams.ma212.midterm.y2021_spring.p2_3
