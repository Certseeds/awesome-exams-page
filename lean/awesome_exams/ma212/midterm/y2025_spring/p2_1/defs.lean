module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-1 的给定对象

原题面：设 $A_1,A_2,A_3$ 是样本空间的一个划分，且
$P(A_1)=0.2$、$P(A_2)=0.5$、$P(B\mid A_1)=0.1$、
$P(B\mid A_2)=0.4$、$P(B\mid A_3)=0.7$。求 $P(A_3\mid B)$。

独立核算与答案：由划分及概率归一性，
$P(A_3)=1-P(A_1)-P(A_2)=1-0.2-0.5=0.3$。
由全概率公式，
$$P(B)=0.2\cdot0.1+0.5\cdot0.4+0.3\cdot0.7
=0.02+0.2+0.21=0.43=\frac{43}{100}.$$
再由贝叶斯公式，
$$P(A_3\mid B)=\frac{P(B\mid A_3)P(A_3)}{P(B)}
=\frac{0.7\cdot0.3}{0.43}=\frac{21}{43}.$$

建模约定：`IsPartition21 A` 表示 $(A_0,A_1,A_2)$ 两两不交且并为全空间；
`condProb21 P A B` 表示 $P(A\mid B)=P(A\cap B)/P(B)$。
题中记号 $A_1,A_2,A_3$ 对应 Lean 中索引 $0,1,2$。
-/

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

/-- 三事件族 $(A_0,A_1,A_2)$ 构成样本空间的可测划分。 -/
def IsPartition21 {Ω : Type*} [MeasurableSpace Ω]
    (A : Fin 3 → Set Ω) : Prop :=
  (∀ i : Fin 3, MeasurableSet (A i)) ∧
    (∀ i j : Fin 3, i ≠ j → A i ∩ A j = ∅) ∧
    (∀ ω : Ω, ∃ i : Fin 3, ω ∈ A i)

/-- 题设概率条件：$A_0,A_1,A_2$ 为划分，$P(A_0)=1/5$、$P(A_1)=1/2$，
且 $P(B\mid A_0)=1/10$、$P(B\mid A_1)=2/5$、$P(B\mid A_2)=7/10$。 -/
def Assumptions21 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Fin 3 → Set Ω) (B : Set Ω) : Prop :=
  IsPartition21 A ∧ MeasurableSet B ∧
    P.real (A 0) = 1 / 5 ∧
    P.real (A 1) = 1 / 2 ∧
    condProb21 P B (A 0) = 1 / 10 ∧
    condProb21 P B (A 1) = 2 / 5 ∧
    condProb21 P B (A 2) = 7 / 10

end

end awesome_exams.ma212.midterm.y2025_spring.p2_1
