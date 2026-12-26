module

public import awesome_exams.ma212.midterm.y2022_fall.p3_1.defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.TypeStar

set_option linter.style.header false

namespace awesome_exams.ma212.midterm.y2022_fall.p3_1

open MeasureTheory

@[expose] public section

/-!
# MA212 2022 秋 期中 解答题 3-1

原题面：学生连续参加两次考试。第一次通过概率为 $p$；
第一次通过时第二次通过概率为 $p$；第一次未通过时第二次通过概率为
$p/2$（$0<p<1$）。
(1) 求至少通过一次（获得资格）的概率；
(2) 已知第二次通过，求第一次通过的条件概率。

独立核算与答案：
(1) $1-(1-p)(1-p/2)=\dfrac{3p}{2}-\dfrac{p^2}{2}$；
(2) $\dfrac{p^2}{p^2+(1-p)p/2}=\dfrac{2p}{1+p}$。
-/

/-- 解答题 3-1(1)：至少通过一次的概率为
$3p/2-p^2/2$。 -/
abbrev p3_1_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (p : ℝ),
    Assumptions31 P A B p →
    P.real (A ∪ B) = 3 * p / 2 - p ^ 2 / 2

/-- 解答题 3-1(2)：在第二次通过条件下第一次通过的条件概率为
$2p/(1+p)$。 -/
abbrev p3_1_2_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (p : ℝ),
    Assumptions31 P A B p →
    condProb31 P A B = 2 * p / (1 + p)

/-- 解答题 3-1 两个小问的合取（按同一组假设合并书写，
避免跨宇宙层引用子命题时产生宇宙元变量）。 -/
abbrev p3_1_stmt : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Set Ω) (p : ℝ),
    Assumptions31 P A B p →
    P.real (A ∪ B) = 3 * p / 2 - p ^ 2 / 2 ∧
      condProb31 P A B = 2 * p / (1 + p)

end

end awesome_exams.ma212.midterm.y2022_fall.p3_1
