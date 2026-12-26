module

public import awesome_exams.ma212.midterm.y2025_spring.p1_3.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-3

原题面：某医学检测对无病者的阳性误报率为 $1/100$，对患病者的阴性漏报率为
$2/100$；患病率为 $1/1000$。求阳性者实际患病的概率。
选项：(A) $\frac{1097}{10000}$、(B) $\frac{98}{1097}$、
(C) $\frac{1001}{10000}$、(D) $\frac{98}{1007}$。

独立核算与答案：记 $D$ 为患病、$T$ 为阳性。则
$P(D)=1/1000$、$P(T\mid D)=98/100$、$P(T\mid D^c)=1/100$。
贝叶斯公式给出
$$P(D\mid T)=\frac{\frac{98}{100}\cdot\frac{1}{1000}}
{\frac{98}{100}\cdot\frac{1}{1000}
 +\frac1{100}\cdot\frac{999}{1000}}
=\frac{98}{1097},$$
正确选项为 (B)。
-/

/-- 选择题 1-3：在题设患病率、灵敏度与假阳性率下，
$P(D\mid T)=98/1097$。 -/
abbrev p1_3_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D T : Set Ω),
    Assumptions13 P D T →
    condProb13 P D T = 98 / 1097

end

end awesome_exams.ma212.midterm.y2025_spring.p1_3
