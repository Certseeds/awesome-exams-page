module

public import awesome_exams.ma212.midterm.y2025_spring.p2_10.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_10

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-10

原题面：设 $X,Y$ 为随机变量，且
$P\{X\ge0,Y\ge0\}=\frac37$，
$P\{X\ge0\}=P\{Y\ge0\}=\frac47$。求 $P\{\max\{X,Y\}\ge0\}$。

独立核算与答案：令 $A=\{X\ge0\}$、$B=\{Y\ge0\}$，则
$\{\max\{X,Y\}\ge0\}=A\cup B$，由容斥
$P(A\cup B)=\frac47+\frac47-\frac37=\frac57$。
-/

/-- 填空题 2-10：由两事件概率及交概率推出
$P(\{\max\{X,Y\}\ge0\})=P(A\cup B)=5/7$。 -/
abbrev p2_10_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω),
    MeasurableSet A → MeasurableSet B →
    P.real (A ∩ B) = 3 / 7 →
    P.real A = 4 / 7 →
    P.real B = 4 / 7 →
    unionProb210 P A B = 5 / 7

end

end awesome_exams.ma212.midterm.y2025_spring.p2_10
