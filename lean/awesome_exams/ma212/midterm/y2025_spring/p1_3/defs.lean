module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2025_spring.p1_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2025 春 期中 选择题 1-3 的给定对象

原题面：某医学检测给出阳性或阴性结果。在没有该疾病的人中，有 $1/100$ 的人
会得到阳性结果；在患有该疾病的人中，有 $2/100$ 的人会得到阴性结果。若每
$1000$ 人中有 $1$ 人患有该疾病，求检测结果为阳性的人实际患病的概率。
选项：(A) $\frac{1097}{10000}$、(B) $\frac{98}{1097}$、
(C) $\frac{1001}{10000}$、(D) $\frac{98}{1007}$。

独立核算与答案：记 $D$ 为患病事件，$T$ 为检测阳性事件。题设给出：
$P(D)=\frac{1}{1000}$，$P(T\mid D)=\frac{98}{100}=0.98$
（因 $2/100$ 的患病者检测为阴性），$P(T\mid D^c)=\frac{1}{100}$。
由贝叶斯公式，
$$P(D\mid T)
=\frac{P(T\mid D)P(D)}
{P(T\mid D)P(D)+P(T\mid D^c)P(D^c)}
=\frac{\frac{98}{100}\cdot\frac{1}{1000}}
{\frac{98}{100}\cdot\frac{1}{1000}+\frac{1}{100}\cdot\frac{999}{1000}}
=\frac{98}{1097},$$
正确选项为 (B)。

建模约定：`condProb13 P A B` 表示条件概率 $P(A\mid B)=P(A\cap B)/P(B)$；
`Assumptions13` 把题设中的患病率、灵敏度与假阳性率写成对 $D,T$ 的条件概率。
-/

/-- 条件概率 $P(A\mid B)=P(A\cap B)/P(B)$。 -/
noncomputable def condProb13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) : ℝ :=
  P.real (A ∩ B) / P.real B

/-- 题设概率条件：$P(D)=\frac1{1000}$、$P(T\mid D)=\frac{98}{100}$、
$P(T\mid D^c)=\frac1{100}$。 -/
def Assumptions13 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : Prop :=
  MeasurableSet D ∧ MeasurableSet T ∧
    P.real D = 1 / 1000 ∧
    condProb13 P T D = 98 / 100 ∧
    condProb13 P T Dᶜ = 1 / 100

end

end awesome_exams.ma212.midterm.y2025_spring.p1_3
