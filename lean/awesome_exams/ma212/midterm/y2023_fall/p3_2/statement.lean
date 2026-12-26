module

public import awesome_exams.ma212.midterm.y2023_fall.p3_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2023_fall.p3_2

open MeasureTheory

@[expose] public section

/-!
# MA212 2023 秋 期中 解答题 3-2

原题面：三类被保险人"谨慎"、"一般"、"鲁莽"占比 $20\%$、$50\%$、$30\%$，
一年内事故概率分别为 $0.05$、$0.15$、$0.3$。
(1) 求发生事故概率；(2) 已知发生事故，求属于"谨慎"类的概率。

独立核算与答案：(1) 由全概率公式
$P(Acc)=0.2\cdot0.05+0.5\cdot0.15+0.3\cdot0.3=0.175=7/40$。
(2) 由贝叶斯公式
$P(C_1\mid Acc)=0.01/0.175=2/35$。
-/

/-- 解答题 3-2(1)：全概率公式给出 $P(Acc)=7/40$。 -/
abbrev p3_2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C1 C2 C3 Acc : Set Ω),
    insuranceSetup32 P C1 C2 C3 Acc →
    P.real Acc = 7 / 40

/-- 解答题 3-2(2)：贝叶斯公式给出 $P(C_1\mid Acc)=2/35$。 -/
abbrev p3_2_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C1 C2 C3 Acc : Set Ω),
    insuranceSetup32 P C1 C2 C3 Acc →
    condProb32 P C1 Acc = 2 / 35

/-- 解答题 3-2 两个小问的合取（合并为同一概率空间上的合取，
避免跨宇宙层引用子命题时产生宇宙元变量）。 -/
abbrev p3_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C1 C2 C3 Acc : Set Ω),
    insuranceSetup32 P C1 C2 C3 Acc →
    P.real Acc = 7 / 40 ∧ condProb32 P C1 Acc = 2 / 35

end

end awesome_exams.ma212.midterm.y2023_fall.p3_2
