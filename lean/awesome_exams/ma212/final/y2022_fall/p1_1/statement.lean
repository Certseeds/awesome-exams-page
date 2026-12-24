module

public import awesome_exams.ma212.final.y2022_fall.p1_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_fall.p1_1

open MeasureTheory
open scoped ProbabilityTheory

@[expose] public section

/-!
# MA212 2022 秋 期末 选择题 1-1

原题面：假设 $A$ 和 $B$ 是两个随机事件，且 $P(A\mid B)=0.6$，
$P(B\mid A)=0.5$，$P(A\cup B)=0.8$。则 $P(A)$ 的值为（ ）。
- (A) $0.6$
- (B) $0.5$
- (C) $0.4$
- (D) $0.3$

独立计算与答案：
$P(A\cap B)=0.6P(B)=0.5P(A)$，于是 $P(B)=\frac56P(A)$，
$0.8=P(A\cup B)=P(A)+P(B)-P(A\cap B)
=P(A)+\frac56P(A)-\frac12P(A)=\frac43P(A)$，
故 $P(A)=0.6$。正确选项为 **(A)**。

形式化约定：命题对任意概率空间与任意两个可测事件 $A,B$ 成立，
条件概率由 `condProb` 给出；结论断言 $P(A)=3/5$（即选项 A）。
-/

/-- 选择题 1-1（正确选项 A）：在 $P(A\mid B)=0.6$、$P(B\mid A)=0.5$、
$P(A\cup B)=0.8$ 的条件下，必有 $P(A)=0.6$。 -/
abbrev p1_1_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω), MeasurableSet A → MeasurableSet B →
    condProb μ B A = 3 / 5 → condProb μ A B = 1 / 2 →
    μ.real (A ∪ B) = 4 / 5 → μ.real A = 3 / 5

end

end awesome_exams.ma212.final.y2022_fall.p1_1
