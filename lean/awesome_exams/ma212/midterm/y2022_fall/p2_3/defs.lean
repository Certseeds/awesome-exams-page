module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p2_3

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 填空题 2-3 的给定对象

原题面：已知 $P(A)=1/4$、$P(B\mid A)=1/3$、$P(A\mid B)=1/2$，
求 $P(A\cup B)$。

独立核算与答案：由
$$P(A\cap B)=P(B\mid A)P(A)=\frac13\cdot\frac14=\frac1{12},$$
再由
$$P(B)=\frac{P(A\cap B)}{P(A\mid B)}
=\frac{1/12}{1/2}=\frac16,$$
最后由加法公式
$$P(A\cup B)=P(A)+P(B)-P(A\cap B)
=\frac14+\frac16-\frac1{12}=\frac13.$$
-/

/-- 实值条件概率 $P(Y\mid X)=P(X\cap Y)/P(X)$。 -/
noncomputable def condProb23 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Set Ω) : ℝ :=
  P.real (X ∩ Y) / P.real X

end

end awesome_exams.ma212.midterm.y2022_fall.p2_3
