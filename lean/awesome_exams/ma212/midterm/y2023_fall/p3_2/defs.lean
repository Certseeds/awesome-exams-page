module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-2 的给定对象

原题面：保险公司将被保险人分为"谨慎"、"一般"、"鲁莽"三类，
三类人一年内发生事故的概率分别为 $0.05,0.15,0.3$。
"谨慎"占 $20\%$、"一般"占 $50\%$、"鲁莽"占 $30\%$。
(1) 求一名被保险人在一年内发生事故的概率；
(2) 若已知发生了事故，求他属于"谨慎"类的概率。

独立核算与答案：设 $C_1,C_2,C_3$ 分别为三类人，$Acc$ 为事故。
$P(C_1)=1/5,P(C_2)=1/2,P(C_3)=3/10$，
且 $P(Acc\mid C_1)=1/20,P(Acc\mid C_2)=3/20,P(Acc\mid C_3)=3/10$。
全概率公式给出
$$P(Acc)=\frac15\cdot\frac1{20}+\frac12\cdot\frac3{20}
+\frac3{10}\cdot\frac3{10}
=\frac1{100}+\frac3{40}+\frac9{100}
=\frac7{40}=0.175.$$
再由贝叶斯公式，
$$P(C_1\mid Acc)=\frac{P(Acc\mid C_1)P(C_1)}{P(Acc)}
=\frac{1/100}{7/40}=\frac2{35}.$$

建模说明：`insuranceSetup32` 记录三类事件构成 $\Omega$ 的划分，
给出各类先验概率及乘积形式的事故条件概率
$P(Acc\cap C_i)=P(Acc\mid C_i)P(C_i)$；
`condProb32` 为条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。
-/

/-- 保险问题的抽象设置：三类构成划分，并给出先验概率与
事故条件概率（乘积形式）。 -/
def insuranceSetup32 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C1 C2 C3 Acc : Set Ω) : Prop :=
  MeasurableSet C1 ∧ MeasurableSet C2 ∧ MeasurableSet C3 ∧
  MeasurableSet Acc ∧
  Disjoint C1 C2 ∧ Disjoint C1 C3 ∧ Disjoint C2 C3 ∧
  C1 ∪ C2 ∪ C3 = Set.univ ∧
  P.real C1 = 1 / 5 ∧ P.real C2 = 1 / 2 ∧ P.real C3 = 3 / 10 ∧
  P.real (Acc ∩ C1) = (1 / 20) * P.real C1 ∧
  P.real (Acc ∩ C2) = (3 / 20) * P.real C2 ∧
  P.real (Acc ∩ C3) = (3 / 10) * P.real C3

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb32 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

end

end awesome_exams.ma212.midterm.y2023_fall.p3_2
