module

public import awesome_exams.ma212.midterm.y2025_spring.p2_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 填空题 2-1

原题面：设 $A_1,A_2,A_3$ 是样本空间的一个划分，且
$P(A_1)=0.2$、$P(A_2)=0.5$、$P(B\mid A_1)=0.1$、
$P(B\mid A_2)=0.4$、$P(B\mid A_3)=0.7$。求 $P(A_3\mid B)$。

独立核算与答案：由划分和归一性，
$P(A_3)=0.3$。全概率公式给出
$P(B)=0.2\cdot0.1+0.5\cdot0.4+0.3\cdot0.7=0.43=\frac{43}{100}$，
再由贝叶斯公式
$$P(A_3\mid B)=\frac{0.7\cdot0.3}{0.43}=\frac{21}{43}.$$
-/

/-- 填空题 2-1：划分条件下 $P(A_3)=3/10$、$P(B)=43/100$，
且 $P(A_3\mid B)=21/43$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Fin 3 → Set Ω) (B : Set Ω),
    Assumptions21 P A B →
    P.real (A 2) = 3 / 10 ∧
      P.real B = 43 / 100 ∧
      condProb21 P (A 2) B = 21 / 43

end

end awesome_exams.ma212.midterm.y2025_spring.p2_1
