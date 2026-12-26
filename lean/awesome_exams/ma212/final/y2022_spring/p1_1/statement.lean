module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import awesome_exams.ma212.final.y2022_spring.p1_1.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p1_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 春 期末 选择题 1-1

题面：设 $A,B,C$ 三个事件两两独立，则 $A,B,C$ 相互独立的充分必要条件是

- (A) $A$ 与 $BC$ 独立；
- (B) $AB$ 与 $A\cup C$ 独立；
- (C) $AB$ 与 $AC$ 独立；
- (D) $A\cup B$ 与 $A\cup C$ 独立。

独立核算：由两两独立，$P(BC)=P(B)P(C)$，于是
$$P(A\cap B\cap C)=P(A)P(BC)\iff P(A\cap B\cap C)=P(A)P(B)P(C),$$
而 $P(A\cap B\cap C)=P(A)P(BC)$ 正是 $A$ 与 $BC$ 独立（选项 A）。
其余选项：忽略零概率退化情形，
(B) 化为 $P(AB)=P(AB)P(A\cup C)$；
(C) 化为 $P(ABC)=P(AB)P(AC)=P(A)^2P(B)P(C)$；
(D) 化为 $P(A\cup BC)=P(A\cup B)P(A\cup C)$。
这些条件均与三事件乘积公式不等价，故正确选项为 (A)。
-/

/-- 1-1 题：在 $A,B,C$ 两两独立的前提下，
$A,B,C$ 相互独立当且仅当 $A$ 与 $BC$ 独立（选项 A）；
同时以反例否定 (B)、(C)、(D) 为相互独立的必要条件。 -/
abbrev p1_1_stmt : Prop :=
  (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    pairwiseIndep μ A B C → (mutualIndep μ A B C ↔ optionA μ A B C)) ∧
  ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    pairwiseIndep μ A B C → (mutualIndep μ A B C ↔ optionB μ A B C)) ∧
  ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    pairwiseIndep μ A B C → (mutualIndep μ A B C ↔ optionC μ A B C)) ∧
  ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    pairwiseIndep μ A B C → (mutualIndep μ A B C ↔ optionD μ A B C))

end

end awesome_exams.ma212.final.y2022_spring.p1_1
