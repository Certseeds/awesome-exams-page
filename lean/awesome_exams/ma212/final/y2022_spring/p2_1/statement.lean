module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import awesome_exams.ma212.final.y2022_spring.p2_1.defs

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2022_spring.p2_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 春 期末 填空题 2-1

题面：设 $A,B$ 是两事件，$P(A)=P(\overline B)$，$P(A\mid B)=0.2$，
$P(B\mid A)=0.3$，则 $P(A)=$ $\underline{\quad\quad\quad}$。

独立核算：记 $p=P(A)$、$q=P(B)$。由 $P(A)=P(\overline B)$ 得
$p=1-q$，即 $q=1-p$。由条件概率公式
$P(A\mid B)=P(AB)/P(B)=0.2$ 与 $P(B\mid A)=P(AB)/P(A)=0.3$，得
$P(AB)=0.2q=0.3p$。因为 $0.2q=0.3p$ 且 $q=1-p$，所以
$0.2(1-p)=0.3p$，即 $0.2=0.5p$，解得 $p=0.4=\frac25$。
（此时 $P(B)=\frac35$，$P(AB)=\frac3{25}$，验证 $P(A\mid B)=1/5$、
$P(B\mid A)=3/10$，均符合题设。）

答案：$P(A)=\dfrac25$。
-/

/-- 第 2-1 题：在题设条件下 $P(A)=2/5$。 -/
abbrev p2_1_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω), MeasurableSet A → MeasurableSet B →
    prob μ A = prob μ Bᶜ →
    condProb μ A B = 1 / 5 →
    condProb μ B A = 3 / 10 →
    prob μ A = 2 / 5

end

end awesome_exams.ma212.final.y2022_spring.p2_1
