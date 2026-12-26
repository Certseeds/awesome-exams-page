module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 填空题 2-1 的给定对象

原题面：设 $A,B,C$ 是三个相互独立的事件，且
$P(A)=P(B)=\frac12$、$P(C)=\frac13$，则 $A,B,C$ 中至多一个发生的概率为
$\underline{\quad\quad\quad}$。

独立核算与答案：三事件相互独立给出
$P(AB)=1/4$、$P(AC)=P(BC)=1/6$、$P(ABC)=1/12$。
恰有零个发生：
$P(A^cB^cC^c)=1-P(A\cup B\cup C)=1/6$；
恰有一个发生：
$$P(A B^c C^c)+P(A^c B C^c)+P(A^c B^c C)
=\frac16+\frac16+\frac1{12}=\frac5{12}.$$
故至多一个发生的概率为
$\frac16+\frac5{12}=\frac7{12}$。

建模说明：`mutuallyIndep21` 记录相互独立所需的两两独立及三重独立条件；
`atMostOne21` 为恰有零个发生与恰有一个发生的四个两两不交事件之并的概率。
-/

/-- 三事件 $A,B,C$ 相互独立（两两独立且三重独立）。 -/
noncomputable def mutuallyIndep21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C : Set Ω) : Prop :=
  P.real (A ∩ B) = P.real A * P.real B ∧
  P.real (A ∩ C) = P.real A * P.real C ∧
  P.real (B ∩ C) = P.real B * P.real C ∧
  P.real (A ∩ B ∩ C) = P.real A * P.real B * P.real C

/-- $A,B,C$ 中至多一个发生的概率：恰有零个或恰有一个发生的概率。 -/
noncomputable def atMostOne21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B C : Set Ω) : ℝ :=
  P.real ((A ∩ Bᶜ ∩ Cᶜ) ∪ (Aᶜ ∩ B ∩ Cᶜ) ∪
    (Aᶜ ∩ Bᶜ ∩ C) ∪ (Aᶜ ∩ Bᶜ ∩ Cᶜ))

end

end awesome_exams.ma212.midterm.y2023_fall.p2_1
