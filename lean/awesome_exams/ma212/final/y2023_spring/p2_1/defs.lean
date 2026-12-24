module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2023_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 春 期末 填空题 2-1 的给定对象

题面：设 $A,B$ 为两事件，$P(A)=0.4,\ P(B)=0.4,\ P(A\mid B)=0.5$，
求 $P(A\cup B)$。

`condProb21 P A B` 表示在概率测度 $P$ 下条件概率 $P(A\mid B)
=P(A\cap B)/P(B)$。
-/

/-- 条件概率 $P(A\mid B)$。 -/
noncomputable def condProb21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

end

end awesome_exams.ma212.final.y2023_spring.p2_1
