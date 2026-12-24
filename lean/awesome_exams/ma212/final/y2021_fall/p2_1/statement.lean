module

public import awesome_exams.ma212.final.y2021_fall.p2_1.defs
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2021_fall.p2_1

open MeasureTheory ProbabilityTheory

@[expose] public section

/-!
# MA212 2021 秋 期末 填空题 2-1

原题面：已知 $P(A)=\frac14$，$P(BC\mid A)=\frac18$，则事件 $A,B,C$
至少有一个不发生的概率是 ______。

独立核算与答案：$P(A\cap B\cap C)=P(A)\,P(BC\mid A)
=\frac14\cdot\frac18=\frac1{32}$，故至少有一个不发生的概率为
$$P((A\cap B\cap C)^c)=1-\frac1{32}=\frac{31}{32}.$$
-/

/-- 2-1 题：在 $P(A)=\frac14$、$P(B\cap C\mid A)=\frac18$ 条件下，
$A,B,C$ 至少有一个不发生的概率为 $\frac{31}{32}$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω),
    MeasurableSet A → MeasurableSet B → MeasurableSet C →
    μ.real A = (1 : ℝ) / 4 →
    condProbReal μ (B ∩ C) A = (1 : ℝ) / 8 →
    μ.real (A ∩ B ∩ C)ᶜ = (31 : ℝ) / 32

end

end awesome_exams.ma212.final.y2021_fall.p2_1
