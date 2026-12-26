module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-1 的给定对象

原题面：一名学生连续参加同一课程的两次考试。第一次通过的概率为
$p$（$0<p<1$）；若第一次通过，第二次通过的概率仍为 $p$；
若第一次未通过，第二次通过的概率为 $p/2$。
(1) 至少通过一次即可获得资格，求获得资格的概率；
(2) 已知第二次通过，求第一次也通过的条件概率。

独立核算与答案：设 $A$ 为第一次通过，$B$ 为第二次通过。
已知 $P(A)=p$、$P(B\mid A)=p$、$P(B\mid A^c)=p/2$。
(1) 获得资格即 $A\cup B$，其对立事件为 $A^c\cap B^c$，故
$$P(A\cup B)=1-P(A^c)P(B^c\mid A^c)
=1-(1-p)\left(1-\frac p2\right)
=\frac{3p}{2}-\frac{p^2}{2}.$$
(2) 由贝叶斯公式
$$P(B)=P(A)P(B\mid A)+P(A^c)P(B\mid A^c)
=p^2+(1-p)\frac p2=\frac{p(1+p)}2,$$
且 $P(A\cap B)=p^2$，故
$$P(A\mid B)=\frac{p^2}{p(1+p)/2}=\frac{2p}{1+p}.$$

建模约定：`Assumptions31` 收集题干条件；`condProb31 P Y X`
表示 $P(Y\mid X)=P(X\cap Y)/P(X)$。
-/

/-- 实值条件概率 $P(Y\mid X)=P(X\cap Y)/P(X)$。 -/
noncomputable def condProb31 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Set Ω) : ℝ :=
  P.real (X ∩ Y) / P.real X

/-- 解答题 3-1 的题设条件。 -/
def Assumptions31 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Set Ω) (p : ℝ) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ 0 < p ∧ p < 1 ∧
    P.real A = p ∧
    condProb31 P B A = p ∧
    condProb31 P B (Aᶜ) = p / 2

end

end awesome_exams.ma212.midterm.y2022_fall.p3_1
