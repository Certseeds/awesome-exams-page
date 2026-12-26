module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2020_unknown.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2020 期中 选择题 1-1 的给定概念

题面：设 $A,B$ 为互斥事件，$P(A)>0$、$P(B)>0$，则正确选项为 (C)
$P(A\mid B)=0$。

`condProb11 P A B` 表示条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。
因 $A,B$ 互斥，$P(A\cap B)=0$，而 $P(B)>0$，故 $P(A\mid B)=0$。
选项 (A) 错误（实际 $P(B\mid A)=0$）；选项 (B) 一般不成立
（$P(A\mid B)=0\ne P(A)>0$）；选项 (D) 要求 $P(A\cap B)=P(A)P(B)>0$，
与互斥矛盾。
-/

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb11 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

end

end awesome_exams.ma212.midterm.y2020_unknown.p1_1
