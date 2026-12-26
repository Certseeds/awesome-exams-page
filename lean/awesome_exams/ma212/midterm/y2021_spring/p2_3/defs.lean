module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2021_spring.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2021 春 期中 填空题 2-3 的给定对象

原题面：设两个事件 $A,B$ 相互独立，二者都不发生的概率为 $1/9$，
$A$ 发生而 $B$ 不发生的概率等于 $B$ 发生而 $A$ 不发生的概率，
则 $P(A)=\underline{\quad\quad\quad}$。

独立核算与答案：记 $a=P(A),\ b=P(B)$。独立性给出 $P(A\cap B)=ab$。
由 $P(A^c\cap B^c)=(1-a)(1-b)=1/9$，以及
$P(A\cap B^c)=a(1-b)$、$P(A^c\cap B)=b(1-a)$ 相等，
得 $a(1-b)=b(1-a)$，即 $a=b$。
于是 $(1-a)^2=1/9$。由概率 $0\le a\le1$ 得 $1-a\ge0$，
故 $1-a=1/3$，即 $a=2/3$。
-/

/-- 填空题 2-3 的条件：$A,B$ 独立，$P(A^c\cap B^c)=1/9$，
且 $P(A\cap B^c)=P(A^c\cap B)$。 -/
def Assumptions23 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧
    P.real (A ∩ B) = P.real A * P.real B ∧
    P.real (Aᶜ ∩ Bᶜ) = 1 / 9 ∧
    P.real (A ∩ Bᶜ) = P.real (Aᶜ ∩ B)

end

end awesome_exams.ma212.midterm.y2021_spring.p2_3
