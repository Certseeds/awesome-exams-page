module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p1_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 选择题 1-2 的给定对象

原题面：已知 $P(B)=0.7$、$P(A\mid B)=0.4$、$P(A\cup B)=0.8$，
下列哪一项是错误的？
A. $P(A\cap B)=0.28$；B. $P(A)=0.38$；C. $P(AB)>0$；
D. $P(AB)=P(A)P(B)$。

独立核算与答案：由条件概率定义
$$P(A\cap B)=P(A\mid B)P(B)=0.4\times0.7=0.28>0,$$
故 A、C 正确。又由加法公式
$$P(A\cap B)=P(A)+P(B)-P(A\cup B)$$
得 $P(A)=0.28+0.8-0.7=0.38$，故 B 正确。但
$P(A)P(B)=0.38\times0.7=0.266\ne0.28=P(A\cap B)$，
故 D 错误。
-/

/-- 实值条件概率 $P(Y\mid X)=P(X\cap Y)/P(X)$。 -/
noncomputable def condProb12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Set Ω) : ℝ :=
  P.real (X ∩ Y) / P.real X

end

end awesome_exams.ma212.midterm.y2022_fall.p1_2
