module

public import awesome_exams.ma212.final.y2020_spring.p2_2.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_2

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-2

原题面：已知事件 $P(A)=0.4$、$P(A\cup\overline B)=0.8$，且 $A$ 与 $B$ 相互独立，
那么 $P(\overline B\mid A)=$ $\underline{\quad\quad\quad}$。

独立核算：
记 $p=P(B)$。由 $A$ 与 $B$ 独立，$A$ 与 $\overline B$ 也独立，故
$P(A\cap\overline B)=P(A)P(\overline B)=0.4(1-p)$。
于是
$$
P(A\cup\overline B)=P(A)+P(\overline B)-P(A\cap\overline B)
=0.4+(1-p)-0.4(1-p)=1-0.6p.
$$
由 $1-0.6p=0.8$ 得 $p=1/3$，从而 $P(\overline B)=2/3$。
又因为 $A$ 与 $\overline B$ 独立且 $P(A)>0$，
$$
P(\overline B\mid A)=\frac{P(A\cap\overline B)}{P(A)}
=P(\overline B)=\frac23.
$$

答案：$\dfrac23$。
-/

/-- 第 2-2 题：在题设条件下，条件概率 $P(\overline B\mid A)=2/3$。 -/
abbrev p2_2_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω), MeasurableSet A → MeasurableSet B →
    μ.real A = 2 / 5 →
    μ.real (A ∪ Bᶜ) = 4 / 5 →
    eventIndep μ A B →
    condProb μ A Bᶜ = 2 / 3

end

end awesome_exams.ma212.final.y2020_spring.p2_2
