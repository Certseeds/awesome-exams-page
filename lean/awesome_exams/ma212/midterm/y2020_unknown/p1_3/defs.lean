module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-3 的给定概念

题面：某元件经两道工序制造，第一道工序次品率为 $p_1$，第二道工序次品率为
$p_2$。问成品率（合格品概率）为哪个选项：
(A) $1-p_1-p_2$；(B) $1-p_1p_2$；(C) $1-p_1-p_2+p_1p_2$；
(D) $(1-p_1)+(1-p_2)$。

答案：(C)。设 $A$ 为第一道工序出次品、$B$ 为第二道工序出次品，
则 $P(A)=p_1,\ P(B)=p_2$，两工序相互独立即 $P(A\cap B)=p_1p_2$。
合格品要求两道工序均未出次品，即 $A^c\cap B^c=(A\cup B)^c$，故
$$P(A^c\cap B^c)=1-P(A\cup B)
=1-[P(A)+P(B)-P(A\cap B)]
=1-p_1-p_2+p_1p_2=(1-p_1)(1-p_2).$$
-/

/-- 事件 $A$ 与 $B$ 独立：$P(A\cap B)=P(A)P(B)$。 -/
def indepEvents13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : Prop :=
  P.real (A ∩ B) = P.real A * P.real B

/-- 两阶段（事件 $A,B$ 均不发生）时的成品率概率 $P(A^c\cap B^c)$。 -/
noncomputable def qualifiedProb13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (Aᶜ ∩ Bᶜ)

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_3
