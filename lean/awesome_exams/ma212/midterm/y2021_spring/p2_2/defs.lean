module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-2 的给定对象

原题面：设两个事件 $A,B$ 满足 $P(AB)=P(\bar A\bar B)$，
若 $P(A)=p$，则 $P(B)=\underline{\quad\quad\quad}$。

独立核算与答案：记 $a=P(A)=p,\ b=P(B)$。由概率测度的容斥公式，
$P(A\cup B)=a+b-P(A\cap B)$，故
$$P(\bar A\bar B)=P((A\cup B)^c)=1-P(A\cup B)=1-a-b+P(A\cap B).$$
条件 $P(A\cap B)=P(\bar A\bar B)$ 即
$P(A\cap B)=1-a-b+P(A\cap B)$，两边消去 $P(A\cap B)$ 得
$a+b=1$，因此 $P(B)=1-p$。
-/

/-- 填空题 2-2 的条件：$A,B$ 可测，$P(A\cap B)=P(A^c\cap B^c)$，
且 $P(A)=p$。 -/
def Assumptions22 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) (p : ℝ) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧
    P.real (A ∩ B) = P.real (Aᶜ ∩ Bᶜ) ∧
    P.real A = p

end

end awesome_exams.ma212.midterm.y2021_spring.p2_2
