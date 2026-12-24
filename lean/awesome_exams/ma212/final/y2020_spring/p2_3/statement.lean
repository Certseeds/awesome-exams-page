module

public import awesome_exams.ma212.final.y2020_spring.p2_3.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_3

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-3

原题面：若随机事件 $A,B$ 相互独立，$P(A)=0.5$、$P(B)=0.2$，
那么 $P(\overline A\cup\overline B)=$ $\underline{\quad\quad\quad}$。

独立核算：
由 De Morgan 律，$\overline A\cup\overline B=\overline{A\cap B}$，
又由独立性与概率的性质，
$$
P(\overline A\cup\overline B)
=1-P(A\cap B)
=1-P(A)P(B)
=1-0.5\times0.2
=0.9=\frac9{10}.
$$

答案：$\dfrac9{10}$。
-/

/-- 第 2-3 题：在题设条件下，$P(\overline A\cup\overline B)=9/10$。 -/
abbrev p2_3_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω), MeasurableSet A → MeasurableSet B →
    μ.real A = 1 / 2 →
    μ.real B = 1 / 5 →
    eventIndep μ A B →
    μ.real (Aᶜ ∪ Bᶜ) = 9 / 10

end

end awesome_exams.ma212.final.y2020_spring.p2_3
