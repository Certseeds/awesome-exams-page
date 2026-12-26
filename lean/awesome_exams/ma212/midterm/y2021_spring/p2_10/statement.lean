module

public import awesome_exams.ma212.midterm.y2021_spring.p2_10.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-10

原题面：设 $X,Y$ 为两个随机变量，且
$P\{X\ge0,\ Y\ge0\}=\frac37$，
$P\{X\ge0\}=P\{Y\ge0\}=\frac47$。
则 $P\{\max\{X,Y\}\ge0\}=\underline{\quad\quad\quad}$。

独立核算与答案：令 $A=\{X\ge0\}$、$B=\{Y\ge0\}$，则
$\{\max\{X,Y\}\ge0\}=A\cup B$，由容斥原理
$$P(A\cup B)=P(A)+P(B)-P(A\cap B)
=\frac47+\frac47-\frac37=\frac57.$$
故填 $\frac57$。
-/

/-- 填空题 2-10：给定概率下 $P(\max\{X,Y\}\ge0)=5/7$
（以抽象事件 $A=\{X\ge0\},B=\{Y\ge0\}$ 的并表达）。 -/
abbrev p2_10_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    Assumptions210 P A B → P.real (A ∪ B) = 5 / 7

end

end awesome_exams.ma212.midterm.y2021_spring.p2_10
