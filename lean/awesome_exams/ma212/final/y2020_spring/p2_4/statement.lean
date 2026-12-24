module

public import awesome_exams.ma212.final.y2020_spring.p2_4.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

namespace awesome_exams.ma212.final.y2020_spring.p2_4

@[expose] public section

open MeasureTheory

/-!
# MA212 2020 春 期末 填空题 2-4

原题面：已知事件 $B_1,B_2,B_3$ 的概率有
$P(B_1)=P(B_2)=P(B_3)=\frac13$，
$P(B_1B_2)=0$，$P(B_1B_3)=P(B_2B_3)=\frac1{16}$，
那么 $P(B_1\cup B_2\cup B_3)=$ $\underline{\quad\quad\quad}$。

独立核算：
由容斥原理，
$$
P(B_1\cup B_2\cup B_3)
=\sum_{i=1}^3 P(B_i)-\sum_{1\le i<j\le3}P(B_iB_j)
 +P(B_1B_2B_3).
$$
因为 $B_1\cap B_2$ 的概率为 $0$，其子集 $B_1\cap B_2\cap B_3$ 的概率也为 $0$。
故
$$
P(B_1\cup B_2\cup B_3)
=\frac13+\frac13+\frac13-0-\frac1{16}-\frac1{16}+0
=1-\frac18=\frac78.
$$

答案：$\dfrac78$。
-/

/-- 第 2-4 题：在题设条件下，$P(B_1\cup B_2\cup B_3)=7/8$。 -/
abbrev p2_4_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B1 B2 B3 : Set Ω),
    MeasurableSet B1 → MeasurableSet B2 → MeasurableSet B3 →
    μ.real B1 = 1 / 3 →
    μ.real B2 = 1 / 3 →
    μ.real B3 = 1 / 3 →
    μ.real (B1 ∩ B2) = 0 →
    μ.real (B1 ∩ B3) = 1 / 16 →
    μ.real (B2 ∩ B3) = 1 / 16 →
    μ.real (union3 B1 B2 B3) = 7 / 8

end

end awesome_exams.ma212.final.y2020_spring.p2_4
